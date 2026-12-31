import Fold
import Repair
namespace Descent

def afterSix (a b c d : Nat) : Bool :=
  ((a == 4 && b == 6 && c == 0) || (a == 6 && b == 3 && c == 1)) && d == 0

set_option maxHeartbeats 1500000 in
theorem six_steps : endings afterSix 6 16 0 0 0 = true := by decide +kernel

-- At the ten-dimensional endpoint only an uncovered bottom plane can
-- survive a suffix budget of four. No choice of a minimum circuit on a
-- smaller sheet is made.
theorem weak_bottom {F T : S} {X : View} {P : S} {n r : Nat}
    (base : Sub F X.aff) (nonlinear : ∃ t, T t ∧ ¬ X.aff t) (cold : ¬Hot X)
    (c : Circuit F n P) (z : F (fun _ => false)) (out : Sub T P)
    (cost : Pay X.cheap r P) (small : r ≤ 4) :
    ∃ a b, Bottom X a b ∧ P (mul a b) ∧ ¬Covers F T X.cheap (mul a b) 4 := by
  rcases first c X.la base z with all | ⟨a,b,ha,hb,hp,mem⟩
  · obtain ⟨t,ht,never⟩ := nonlinear
    exact False.elim (never (all t (out t ht)))
  have bottom : Bottom X a b := ⟨ha,hb,hp⟩
  refine ⟨a,b,bottom,mem,?_⟩
  rintro ⟨D,l,sub,h,t⟩
  obtain ⟨m,rfl,paid⟩ := spend cost X.lc mem (fun y => cold ⟨a,b,bottom,y⟩)
  have v := t z c out (enlarge paid (join_le l sub h))
  omega

theorem six_prefix {P F X Z n} (c : Circuit F n P) (out : Sub targets P)
    (lin : Linear F) (incl : Sub F X.cheap) (t : Sub targets X.cheap)
    (base : ∀ w, F w → ∀ j < 15, mark j w = false)
    (chain : Charges P X Z 6) (receipt : Receipt F targets Z.cheap 5) : 26 ≤ n := by
  exact weighted_prefix (k:=5) c out lin incl t base chain (fun _ p => receipt lin.zero c out p)

-- If g is the only extra direction available in the prefix, no affine
-- combination can earn a unit on a cut where g stays noncheap.
theorem locked_prefix {B Y P : S} {g : W} (ly : Linear Y) (sub : Sub B Y)
    (span : Sub P (join B g)) (still : ¬Y g) : ∀ u, P u → Y u → B u := by
  intro u hu yu
  rcases span u hu with cheap | ⟨v,hv,eq⟩
  · exact cheap
  have e : g = add v u := by rw [eq]; funext i; simp [add]
  have contra : Y g := by rw [e]; exact ly.plus v u (sub _ hv) yu
  exact False.elim (still contra)

#print axioms six_steps
#print axioms weak_bottom
#print axioms six_prefix
#print axioms locked_prefix
end Descent
