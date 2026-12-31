import Renew
namespace Descent

def afterFive (a b c d : Nat) : Bool :=
  ((a == 6 && b == 5 && c == 0) || (a == 8 && b == 2 && c == 1)) && d == 0

set_option maxHeartbeats 1500000 in
theorem five_steps : endings afterFive 5 16 0 0 0 = true := by decide +kernel

-- Two anchored cuts, first in X and then in the actual child. The
-- hypotheses are local to one endpoint; the whole 9-layer is not assumed.
def Children (F T : S) (X : View) (k : Nat) : Prop :=
  Sub F X.aff ∧ (∃ t, T t ∧ ¬X.aff t) ∧ ¬Hot X ∧
  ∀ a b, Bottom X a b → ∃ Y : View,
    Sub X.cheap Y.cheap ∧ Y.cheap (mul a b) ∧ Receipt F T Y.cheap k

theorem two_layers {F T : S} {X : View} (base : Sub F X.aff)
    (target : ∃ t, T t ∧ ¬X.aff t) (cold : ¬Hot X)
    (nested : ∀ a b, Bottom X a b → ∃ Y : View,
      Sub X.cheap Y.cheap ∧ Y.cheap (mul a b) ∧ Children F T Y 4) :
    Receipt F T X.cheap 6 := by
  refine renew base target cold ?_
  intro a b bottom
  obtain ⟨Y,sub,free,init,non,hc,proof⟩ := nested a b bottom
  exact ⟨Y,sub,free,renew init non hc proof⟩

-- The last receipt is required even for a pointwise weight-preserving
-- prefix. A missing second endpoint cannot be inferred from the first.
theorem five_prefix {P F X Z n} (c : Circuit F n P) (out : Sub targets P)
    (lin : Linear F) (incl : Sub F X.cheap) (t : Sub targets X.cheap)
    (base : ∀ w, F w → ∀ j < 15, mark j w = false)
    (chain : Charges P X Z 5) (endpt : Receipt F targets Z.cheap 6) : 26 ≤ n := by
  exact weighted_prefix (k:=6) c out lin incl t base chain (fun _ p => endpt lin.zero c out p)

theorem all_five {P F X Z n} {a b c d : Nat}
    (cc : Circuit F n P) (out : Sub targets P)
    (lin : Linear F) (incl : Sub F X.cheap) (t : Sub targets X.cheap)
    (base : ∀ w, F w → ∀ j < 15, mark j w = false)
    (chain : Charges P X Z 5) (endpt : afterFive a b c d = true)
    (r65 : a = 6 → b = 5 → c = 0 → d = 0 → Receipt F targets Z.cheap 6)
    (r821 : a = 8 → b = 2 → c = 1 → d = 0 → Receipt F targets Z.cheap 6) :
    26 ≤ n := by
  apply five_prefix cc out lin incl t base chain
  simp only [afterFive, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at endpt
  rcases endpt with ⟨side,hd⟩
  rcases side with ⟨⟨ha,hb⟩,hc⟩ | ⟨⟨ha,hb⟩,hc⟩
  · exact r65 ha hb hc hd
  · exact r821 ha hb hc hd

#print axioms five_steps
#print axioms two_layers
#print axioms five_prefix
#print axioms all_five
end Descent
