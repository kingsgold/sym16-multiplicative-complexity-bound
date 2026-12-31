import Cap
namespace Descent

-- X can charge h and continue on either actual coset. Z need not be
-- linear or contain the all-ones point, but must be fully certified.
theorem switch_cell {F T B Z : S} {h : W}
    (lz : Linear Z) (inc : Sub B Z) (mem : Z h)
    (high : Receipt F T Z 4) : Covers F T B h 4 :=
  ⟨Z,lz,inc,mem,high⟩

-- Each first plane must be covered. In particular nonempty missing
-- slopes are harmless only when they contain no complete plane.
theorem affine_four {F T : S} {Y : View} (init : Sub F Y.aff)
    (non : ∃ t, T t ∧ ¬Y.aff t) (cold : ¬Hot Y)
    (faces : ∀ a b, Bottom Y a b → ∃ Z : View,
      Sub Y.cheap Z.cheap ∧ Z.cheap (mul a b) ∧ Receipt F T Z.cheap 3) :
    Receipt F T Y.cheap 4 := renew init non cold faces

theorem ten_by_cosets {F T : S} {X : View} (init : Sub F X.aff)
    (non : ∃ t, T t ∧ ¬X.aff t) (cold : ¬Hot X)
    (planes : ∀ a b, Bottom X a b → Covers F T X.cheap (mul a b) 4) :
    Receipt F T X.cheap 5 := repair init non cold planes

#print axioms switch_cell
#print axioms affine_four
#print axioms ten_by_cosets
end Descent
