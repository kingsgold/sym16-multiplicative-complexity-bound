import Six
namespace Descent

-- A receipt on every anchored child carries to a cold parent. The table
-- of children is for this parent alone, not a complete layer assumption.
theorem renew {F T : S} {X : View} {k : Nat} (base : Sub F X.aff)
    (target : ∃ t, T t ∧ ¬X.aff t) (cold : ¬Hot X)
    (children : ∀ a b, Bottom X a b → ∃ Y : View,
      Sub X.cheap Y.cheap ∧ Y.cheap (mul a b) ∧ Receipt F T Y.cheap k) :
    Receipt F T X.cheap (k+1) := by
  refine repair base target cold ?_
  intro a b bottom
  obtain ⟨Y,sub,free,receipt⟩ := children a b bottom
  exact ⟨Y.cheap,Y.lc,sub,free,receipt⟩

-- The child mask was left open, not proved cheap. Only the missing
-- receipts, and not the old search traces, need to be supplied anew.
theorem finish_shape {F : S} {X : View}
    (base : Sub F X.aff) (target : ∃ t, targets t ∧ ¬X.aff t) (cold : ¬Hot X)
    (old : ∀ a b, Bottom X a b → Covers F targets X.cheap (mul a b) 4 ∨
      ∃ Y : View, Sub X.cheap Y.cheap ∧ Y.cheap (mul a b) ∧
        Receipt F targets Y.cheap 4) : Receipt F targets X.cheap 5 := by
  apply repair base target cold
  intro a b h
  rcases old a b h with prior | ⟨Y,sub,free,extra⟩
  · exact prior
  · exact ⟨Y.cheap,Y.lc,sub,free,extra⟩

theorem all_six {P F X Z n} {a b c d : Nat}
    (circuit : Circuit F n P) (out : Sub targets P)
    (lin : Linear F) (incl : Sub F X.cheap) (t : Sub targets X.cheap)
    (base : ∀ w, F w → ∀ j < 15, mark j w = false)
    (chain : Charges P X Z 6) (endpt : afterSix a b c d = true)
    (r46 : a = 4 → b = 6 → c = 0 → d = 0 → Receipt F targets Z.cheap 5)
    (r631 : a = 6 → b = 3 → c = 1 → d = 0 → Receipt F targets Z.cheap 5) :
    26 ≤ n := by
  apply six_prefix circuit out lin incl t base chain
  simp only [afterSix, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at endpt
  rcases endpt with ⟨side,hd⟩
  rcases side with ⟨⟨ha,hb⟩,hc⟩ | ⟨⟨ha,hb⟩,hc⟩
  · exact r46 ha hb hc hd
  · exact r631 ha hb hc hd

#print axioms renew
#print axioms finish_shape
#print axioms all_six
end Descent
