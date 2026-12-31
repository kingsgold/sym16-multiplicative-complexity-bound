import Odd
namespace Descent

def afterFour (a b c d : Nat) : Bool :=
  ((a == 8 && b == 4 && c == 0) || (a == 10 && b == 1 && c == 1)) && d == 0

set_option maxHeartbeats 1500000 in
theorem four_steps : endings afterFour 4 16 0 0 0 = true := by decide +kernel

-- Only anchored nine-cells embedded in the stated twelve-cell are needed.
def Grandchildren (F T : S) (Y : View) : Prop :=
  Sub F Y.aff ∧ (∃ t, T t ∧ ¬Y.aff t) ∧ ¬Hot Y ∧
  ∀ a b, Bottom Y a b → ∃ Z : View,
    Sub Y.cheap Z.cheap ∧ Z.cheap (mul a b) ∧ Children F T Z 4

theorem three_layers {F T : S} {X : View} (base : Sub F X.aff)
    (target : ∃ t, T t ∧ ¬X.aff t) (cold : ¬Hot X)
    (nested : ∀ a b, Bottom X a b → ∃ Y : View,
      Sub X.cheap Y.cheap ∧ Y.cheap (mul a b) ∧ Grandchildren F T Y) :
    Receipt F T X.cheap 7 := by
  refine renew base target cold ?_
  intro a b bottom
  obtain ⟨Y,sub,free,init,non,hc,proof⟩ := nested a b bottom
  exact ⟨Y,sub,free,two_layers init non hc proof⟩

theorem four_prefix {P F X Z n} (c : Circuit F n P) (out : Sub targets P)
    (lin : Linear F) (incl : Sub F X.cheap) (t : Sub targets X.cheap)
    (base : ∀ w, F w → ∀ j < 15, mark j w = false)
    (chain : Charges P X Z 4) (endpt : Receipt F targets Z.cheap 7) : 26 ≤ n := by
  exact weighted_prefix (k:=7) c out lin incl t base chain (fun _ p => endpt lin.zero c out p)

theorem all_four {P F X Z n} {a b c d : Nat}
    (cc : Circuit F n P) (out : Sub targets P)
    (lin : Linear F) (incl : Sub F X.cheap) (t : Sub targets X.cheap)
    (base : ∀ w, F w → ∀ j < 15, mark j w = false)
    (chain : Charges P X Z 4) (endpt : afterFour a b c d = true)
    (r84 : a = 8 → b = 4 → c = 0 → d = 0 → Receipt F targets Z.cheap 7)
    (r1011 : a = 10 → b = 1 → c = 1 → d = 0 → Receipt F targets Z.cheap 7) :
    26 ≤ n := by
  apply four_prefix cc out lin incl t base chain
  simp only [afterFour, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at endpt
  rcases endpt with ⟨side,hd⟩
  rcases side with ⟨⟨ha,hb⟩,hc⟩ | ⟨⟨ha,hb⟩,hc⟩
  · exact r84 ha hb hc hd
  · exact r1011 ha hb hc hd

#print axioms four_steps
#print axioms three_layers
#print axioms four_prefix
#print axioms all_four
end Descent
