import Four
namespace Descent

-- If the first useful product already lies inside B, charge the first
-- exit of the entire free closure, not the first non-affine signal.
theorem free_exit_three {F T B K : S} (l : Linear B) (b : Barrier F T B K)
    (tickets : ∀ a c, K a → K c → ¬ B (mul a c) → Covers F T B (mul a c) 2) :
    Receipt F T B 3 := choose_exit l b tickets

-- A full lower bound on a subspace is inherited by its parent. A
-- conditional lower bound cannot be passed in place of the argument.
theorem inherit_three {F T B Y : S} (inc : Sub B Y)
    (done : Receipt F T Y 3) : Receipt F T B 3 :=
  restrict_receipt inc done

-- An affine sheet with no cheap non-affine product is strong if its
-- conditional receipt holds, whether or not the sheet contains the origin.
theorem upgrade_sheet {F T : S} {X : View} (base : Sub F X.aff)
    (nt : ∃ t, T t ∧ ¬ X.aff t) (cold : ¬Hot X)
    (q : ∀ a b, Bottom X a b → ¬ X.cheap (mul a b) → Covers F T X.cheap (mul a b) 2) :
    Receipt F T X.cheap 3 := by
  apply pair_repair base nt cold
  intro a b h
  exact q a b h (fun bad => cold ⟨a,b,h,bad⟩)

#print axioms free_exit_three
#print axioms inherit_three
#print axioms upgrade_sheet
end Descent
