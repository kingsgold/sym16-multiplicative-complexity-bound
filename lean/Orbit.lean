import Conditional
namespace Descent

-- Work with unnormalised functions. Recentering at the first point costs
-- only a constant, and is accounted for by admissible membership below.
def pre (s : Nat → Nat) (w : W) : W := fun x => w (s x)

theorem orbit_barrier {F T B E : S} {g h : W} (s : Nat → Nat)
    (l : Linear B) (hf : ∀ w, F w → F (pre s w))
    (hb : ∀ w, B w → B (pre s w))
    (ht : ∀ t, T t → ∃ u, T u ∧ ∃ c, F c ∧ add c (pre s u) = t)
    (hg : join B g (pre s h)) (wall : Barrier F T (join B g) E) :
    Barrier F T (join B h) (fun w => E (pre s w)) := by
  obtain ⟨base,lin,⟨t,target,miss⟩,closed⟩ := wall
  obtain ⟨u,hu,c,hc,eq⟩ := ht t target
  refine ⟨fun w hw => base _ (hf w hw),⟨lin.zero,?_⟩,⟨u,hu,?_⟩,?_⟩
  · exact fun a b ha hb => lin.plus (pre s a) (pre s b) ha hb
  · intro v
    apply miss
    rw [← eq]
    exact lin.plus c (pre s u) (base c hc) v
  · intro a b ha hv inside
    apply closed (pre s a) (pre s b) ha hv
    change join B g (pre s (mul a b))
    have step : ∀ w, join B h w → join B g (pre s w) := by
      rintro w (hw | ⟨v,hw,rfl⟩)
      · exact Or.inl (hb w hw)
      · exact (linear_join l g).plus (pre s v) _ (Or.inl (hb v hw)) hg
    exact step _ inside

-- On real threshold outputs it is enough that at least one target is
-- missing after the change of coordinates: a linear combination of the
-- targets and constants may serve as the witness.
theorem missing_generator {T E : S} (missing : ¬ Sub T E) : ∃ t, T t ∧ ¬E t := by
  apply Classical.byContradiction
  intro h
  exact missing (fun t ht => Classical.byContradiction (fun bad => h ⟨t,ht,bad⟩))

#print axioms orbit_barrier
#print axioms missing_generator
end Descent
