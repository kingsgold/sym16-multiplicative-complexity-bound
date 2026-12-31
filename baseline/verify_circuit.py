"""Exact sym-v1 verifier: Python integers as full truth vectors, then ANF."""
from math import comb
from pathlib import Path
import re
import sys


class Reject(ValueError):
    pass


def require(condition, code):
    if not condition:
        raise Reject(code)


def parse(data, expected):
    require(len(data) <= 16384 and data.endswith(b"\n"), "format")
    lines = data[:-1].split(b"\n")

    def fields(row, tag, count):
        words = row.split(b" ")
        require(len(words) == count + 1 and words[0] == tag and
                all(re.fullmatch(rb"0|[1-9][0-9]{0,18}", w) for w in words[1:]), "format")
        return tuple(map(int, words[1:]))

    n, a, d = fields(lines[0], b"sym-v1", 3)
    require(1 <= n <= 16 and n == expected, "target")
    require(a + n + 1 <= 63 and len(lines) == 1 + a + n, "size")
    gates = [fields(row, b"&", 2) for row in lines[1:1+a]]
    outputs = [fields(row, b"=", 1)[0] for row in lines[1+a:]]
    return n, a, d, gates, outputs


def columns(n):
    rows = 1 << n
    result = []
    for j in range(n):
        half = 1 << j
        block = ((1 << half) - 1) << half
        size = 2 * half
        while size < rows:
            block |= block << size
            size *= 2
        result.append(block)
    return result


def mobius(table, inputs):
    for j, mask in enumerate(inputs):
        table ^= (table << (1 << j)) & mask
    return table


def verify(data, expected):
    n, a, d, gates, outputs = parse(data, expected)
    rows = 1 << n
    inputs = columns(n)
    vals = inputs + [(1 << rows) - 1]
    depths = [0] * len(vals)

    def affine(mask):
        require(mask.bit_length() <= len(vals), "ref")
        v = depth = 0
        while mask:
            bit = mask & -mask
            i = bit.bit_length() - 1
            v ^= vals[i]
            depth = max(depth, depths[i])
            mask ^= bit
        return v, depth

    for left, right in gates:
        l, dl = affine(left)
        r, dr = affine(right)
        vals.append(l & r)
        depths.append(1 + max(dl, dr))

    results = [affine(m) for m in outputs]
    live = 0
    for m in outputs:
        live |= m
    for i in reversed(range(a)):
        require(live & (1 << (n + 1 + i)), "dead")
        live |= gates[i][0] | gates[i][1]
    require(max(h for _, h in results) == d, "depth")

    layers = [bytearray((rows + 7) // 8) for _ in range(n + 1)]
    for x in range(rows):
        layers[x.bit_count()][x // 8] |= 1 << (x % 8)
    weight = [int.from_bytes(layer, "little") for layer in layers]
    truth = 0
    for k in range(n, 0, -1):
        truth |= weight[k]
        table = results[k - 1][0]
        require(table == truth, "truth")
        # Coefficient of any degree-j monomial in T_k = C(j-1,k-1) mod 2.
        anf = sum(weight[j] for j in range(k, n + 1) if comb(j - 1, k - 1) % 2)
        require(mobius(table, inputs) == anf, "anf")
    return f"OK {n} {a} {d} {rows}"


def self_test():
    require(mobius(0b1000, columns(2)) == 0b1000, "and-anf")
    require(mobius(0b1110, columns(2)) == 0b1110, "or-anf")
    require(mobius(0b0110, columns(2)) == 0b0110, "xor-anf")
    require(mobius(0b1111, columns(2)) == 1, "one-anf")
    fixture = b"sym-v1 2 1 1\n& 1 2\n= 11\n= 8\n"
    require(verify(fixture, 2) == "OK 2 1 1 4", "positive")
    for src, dst, code in [(b"& 1", b"& 8", "ref"), (b"= 11", b"= 8", "truth"),
                           (b"1 1\n", b"1 0\n", "depth")]:
        try:
            verify(fixture.replace(src, dst), 2)
        except Reject as exc:
            require(str(exc) == code, "wrong-rejection")
        else:
            raise Reject("accepted-tamper")
    print("OK self-test")


if __name__ == "__main__":
    try:
        if sys.argv[1:] == ["--self-test"]:
            self_test()
        elif len(sys.argv) == 3:
            with Path(sys.argv[2]).open("rb") as f:
                print(verify(f.read(16385), int(sys.argv[1])))
        else:
            sys.exit("usage: verify_circuit.py N witness.xag | --self-test")
    except Reject as err:
        sys.exit(f"REJECT {err}")
