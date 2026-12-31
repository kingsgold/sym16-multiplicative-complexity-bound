import Five
namespace Descent

-- A proper product closure on a section also blocks any smaller allowed
-- set of signals. E may contain many more signals than the circuit prefix.
theorem pull_barrier {F T D Y E : S} (sub : Sub D Y)
    (wall : Barrier F T Y E) : Barrier F T D E := by
  obtain ⟨init,lin,miss,closed⟩ := wall
  exact ⟨init,lin,miss,fun a b ha hb h => closed a b ha hb (sub _ h)⟩

-- Project the second product to a section which already kills h, or
-- take Y = join B h for the full-table fallback. Never assume h and g
-- are adjacent, or that the projected circuit is a minimal one.
theorem pair_ticket {F T B K : S} {h : W} (l : Linear B)
    (firstWall : Barrier F T (join B h) K)
    (next : ∀ a b, K a → K b → ¬join B h (mul a b) →
      ∃ Y E, Linear Y ∧ Sub B Y ∧ Y h ∧ Barrier F T (join Y (mul a b)) E) :
    Covers F T B h 2 := by
  refine ⟨join B h,linear_join l h,fun _ x => Or.inl x,in_join l h,?_⟩
  intro n P r z c out pay
  refine one_obstruction firstWall (linear_join l h) ?_ z c out pay
  intro a b ha hb non
  obtain ⟨Y,E,ly,sub,free,barrier⟩ := next a b ha hb non
  refine ⟨E,pull_barrier ?_ barrier⟩
  exact join_le (linear_join ly _) (fun w hw => Or.inl (join_le ly sub free w hw)) (in_join ly _)

theorem pair_repair {F T : S} {X : View}
    (base : Sub F X.aff) (nt : ∃ t, T t ∧ ¬X.aff t) (cold : ¬Hot X)
    (tickets : ∀ a b, Bottom X a b → Covers F T X.cheap (mul a b) 2) :
    Receipt F T X.cheap 3 := repair base nt cold tickets

#print axioms pull_barrier
#print axioms pair_ticket
#print axioms pair_repair
end Descent
