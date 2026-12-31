import Orbit
namespace Descent

-- If all anchored 7D sections have demand 2, even a hot parent has a
-- conditional receipt for any observed noncheap affine product. An affine
-- product is not assumed to be the first gate of the restricted circuit.
theorem conditional_from_faces {F T P : S} {X : View} {a b : W} {r n : Nat}
    (available : ∀ u v, Bottom X u v → Covers F T X.cheap (mul u v) 2)
    (ha : X.aff a) (hb : X.aff b) (nonlinear : ¬ X.aff (mul a b))
    (mem : P (mul a b)) (bad : ¬ X.cheap (mul a b))
    (z : F (fun _ => false)) (c : Circuit F n P) (out : Sub T P)
    (cost : Pay X.cheap r P) : 3 ≤ r := by
  exact present_product X.lc (available a b ⟨ha,hb,nonlinear⟩) mem bad z c out cost

-- For a fixed independent pair in the image, every preimage is the sum
-- of an independently chosen kernel element and the selected lift.
theorem lift_fibre {P : W → W} (linear : ∀ a b, P (add a b) = add (P a) (P b))
    {a b : W} (same : P a = P b) :
    ∃ k, P k = (fun _ => false) ∧ add b k = a := by
  refine ⟨add a b,?_,?_⟩
  · rw [linear, same]
    funext i
    simp [add]
  · funext i
    simp only [add]
    cases a i <;> cases b i <;> rfl

-- If a projected factor is zero or the two factors coincide, the product
-- stays in the cheap set. The truth table is recentered at the origin.
theorem projected_dependent {Y : S} (ly : Linear Y) {a b : W} (ha : Y a)
    (dep : a = (fun _ => false) ∨ b = (fun _ => false) ∨ a = b) : Y (mul a b) := by
  rcases dep with h | h | h
  · rw [h]
    exact ly.zero
  · have s : mul a b = (fun _ => false) := by funext i; simp [mul,h]
    exact s.symm ▸ ly.zero
  · have s : mul a b = a := by funext i; simp [mul,h]
    rw [s]
    exact ha

#print axioms conditional_from_faces
#print axioms lift_fibre
#print axioms projected_dependent
end Descent
