import Projection
namespace Descent

-- A witness missing on any affine section is missing globally. Here Y is
-- the pullback of the cheap signals on that section, including constants.
theorem subface_cost {F T Y Z : S} (inc : Sub Y Z) (bound : Receipt F T Z 2) :
    Receipt F T Y 2 := by
  intro n P r z c out cost
  exact bound z c out (enlarge cost inc)

-- On either parallel section the first product becomes affine. If the
-- second is noncheap, the sheet must charge it; otherwise spend it before
-- restriction. No assumption that this sheet contains the zero input.
theorem opposite_sheet {F T B K Y : S} {h : W}
    (l : Linear B) (inside : Y h) (sub : Sub B Y) (ly : Linear Y)
    (firstWall : Barrier F T (join B h) K)
    (base : Receipt F T Y 2)
    (paid : ∀ a b, K a → K b → ¬Y (mul a b) → Covers F T Y (mul a b) 2) :
    Covers F T B h 3 := by
  refine ⟨join B h,linear_join l h,fun _ q => Or.inl q,in_join l h,?_⟩
  exact anchored_exit (linear_join l h) firstWall ly (join_le ly sub inside) base paid

-- With a full set of receipts no uncharged prime plane is left over.
theorem choose_side {F T : S} {X : View}
    (base : Sub F X.aff) (nt : ∃ t, T t ∧ ¬X.aff t) (cold : ¬Hot X)
    (anySide : ∀ a b, Bottom X a b → Covers F T X.cheap (mul a b) 3) :
    Receipt F T X.cheap 4 := repair base nt cold anySide

#print axioms subface_cost
#print axioms opposite_sheet
#print axioms choose_side
end Descent
