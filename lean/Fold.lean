import Descent
namespace Descent

-- A pointwise check of the positive two-fold construction. For the layer
-- counting theorem below, the unit carried by a wire is its multiplicity.
theorem fold_sum (a b c : Bool) :
    a.toNat + b.toNat + c.toNat =
    (a ^^ b ^^ c).toNat + 2 * (((a ^^ c) && (b ^^ c)) ^^ c).toNat := by
  cases a <;> cases b <;> cases c <;> rfl

-- A matched column pair on the old section has multiplicities m and 2k.
-- The three new columns have multiplicity k, and the fourth has m-k.
-- If all four were present the columns would be dependent. Independence
-- therefore forces m = k. Two affected pairs would share an XOR.
theorem four_relation (x y u : Bool) :
    (x ^^ (x ^^ u) ^^ y ^^ (y ^^ u)) = false := by
  cases x <;> cases y <;> cases u <;> rfl

theorem budget_drop (h q m : Nat) (dim : q ≤ m) (gain : q + 2 ≤ h) :
    (m + 1 - h) + 1 ≤ (m - q) ∨ m + 1 < h := by omega

-- The actual geometric interpretation of the good set is checked outside
-- Lean, by the odd-column identity and a finite list of exceptional codes.
inductive Lift {I : Type} (edge : I → I → Prop) : I → Nat → Prop where
  | zero (x) : Lift edge x 0
  | step {x y n} : edge x y → Lift edge y n → Lift edge x (n+1)

theorem lift_limit {I : Type} {edge : I → I → Prop} (good : I → Prop) (h : I → Nat)
    (drop : ∀ x y, good x → edge x y → good y ∧ h y + 1 ≤ h x)
    {x n} (base : good x) (path : Lift edge x n) : n ≤ h x := by
  induction path with
  | zero => omega
  | step e _ ih =>
    obtain ⟨b,l⟩ := drop _ _ base e
    have := ih b
    omega

theorem no_three_lifts {I : Type} {edge : I → I → Prop} (good : I → Prop) (h : I → Nat)
    (drop : ∀ x y, good x → edge x y → good y ∧ h y + 1 ≤ h x)
    (zero : I → Prop)
    (catalog : ∀ x, zero x → (good x ∧ h x ≤ 2) ∨ ∀ y, ¬edge x y)
    (x : I) (hx : zero x) : ¬Lift edge x 3 := by
  intro path
  rcases catalog x hx with ⟨gd,small⟩ | none
  · have := lift_limit good h drop gd path
    omega
  · cases path with | step e _ => exact none _ e

-- Exhaust the independent-coordinate count dynamics. A step on a block
-- of at least four equal columns is nonfree by restriction to four slots.
-- In total dimensions >= 10 use the already certified cold layer instead.
-- Multiplicities above 8 are impossible on any valid 16-coordinate input.
def endings (target : Nat → Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, a,b,c,d => target a b c d
  | n+1, a,b,c,d =>
    (a + b + c + d ≥ 10 || (a != 3 && b != 3 && c != 3 && d != 3)) &&
    (a < 3 || endings target n (a-2) (b+1) c d) &&
    (b < 3 || endings target n a (b-2) (c+1) d) &&
    (c < 3 || endings target n a b (c-2) (d+1)) && d < 3

def afterNine (a b c d : Nat) : Bool := a == 2 && b == 3 && c == 2 && d == 0
def afterEight (a b c d : Nat) : Bool :=
  ((a == 2 && b == 5 && c == 1) || (a == 4 && b == 2 && c == 2)) && d == 0

set_option maxHeartbeats 1500000 in
theorem nine_steps : endings afterNine 9 16 0 0 0 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem eight_steps : endings afterEight 8 16 0 0 0 = true := by decide +kernel

-- This uses only a *supplied* chain of nonfree signals in the same P. No
-- restriction on the suffix or on access to earlier wires is imposed.
inductive Charges (P : S) : View → View → Nat → Prop where
  | nil {X} : Charges P X X 0
  | cons {X Y Z : View} {n} {u : W} : P u → ¬ X.cheap u → Sub X.cheap Y.cheap →
      Y.cheap u → Charges P Y Z n → Charges P X Z (n+1)

theorem prefix_charge {P X Z m r} (chain : Charges P X Z m) (h : Pay X.cheap r P) :
    ∃ q, r = q+m ∧ Pay Z.cheap q P := by
  induction chain generalizing r with
  | nil => exact ⟨r,rfl,h⟩
  | @cons X Y Z n u p bad sub free _ ih =>
    obtain ⟨a,e,v⟩ := spend h X.lc p bad
    obtain ⟨q,t,k⟩ := ih (enlarge v (join_le Y.lc sub free))
    exact ⟨q,by omega,k⟩

theorem weighted_prefix {P F X Z n m k} (c : Circuit F n P) (out : Sub targets P)
    (lin : Linear F) (incl : Sub F X.cheap) (t : Sub targets X.cheap)
    (base : ∀ w, F w → ∀ j < 15, mark j w = false)
    (chain : Charges P X Z m) (suffix : ∀ q, Pay Z.cheap q P → k ≤ q) : 15+m+k ≤ n := by
  obtain ⟨r,e,b⟩ := output_cost out t X.lc 15 (by decide) (priced c) lin incl base
  obtain ⟨q,v,g⟩ := prefix_charge chain b
  have := suffix q g
  omega

#print axioms fold_sum
#print axioms no_three_lifts
#print axioms eight_steps
#print axioms nine_steps
#print axioms weighted_prefix
end Descent
