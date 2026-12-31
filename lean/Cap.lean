import Rebound
namespace Descent

-- A set of even directions containing no complete plane leaves only
-- mixed-parity products. Here `true` indicates an odd direction.
theorem cap_parity (a b : Bool) (noPlane : ¬ (a = false ∧ b = false)) :
    (a = true ∧ b = false ∧ (a ^^ b) = true) ∨
    (a = false ∧ b = true ∧ (a ^^ b) = true) ∨
    (a = true ∧ b = true ∧ (a ^^ b) = false) := by
  cases a <;> cases b <;> simp_all

-- The other direction need not be an ordinary conditional receipt:
-- only a ticket for the actual h on the chosen sheet is used.
theorem cap_lift {F T D Z : S} {h g : W} (lz : Linear Z)
    (inc : Sub D (join Z h)) (inside : join Z h g)
    (base : Receipt F T Z 2) (odd : ¬ Z h → Covers F T Z h 2) :
    Covers F T D g 2 := even_branch lz inc inside (Or.inr ⟨base,odd⟩)

-- Neither receipt is charged twice; choose by the second plane.
theorem cap_cover {F T B K : S} {h : W} (lb : Linear B)
    (wall : Barrier F T (join B h) K)
    (all : ∀ a b, K a → K b → ¬join B h (mul a b) →
      Covers F T (join B h) (mul a b) 2) : Covers F T B h 3 := by
  exact ⟨_,linear_join lb h,fun _ q => Or.inl q,in_join lb h,
    choose_exit (linear_join lb h) wall all⟩

#print axioms cap_parity
#print axioms cap_lift
#print axioms cap_cover
end Descent
