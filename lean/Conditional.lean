import Pair
namespace Descent

-- Replay the two r05 rules here against exactly the current interfaces.
-- An eight-dimensional conditional receipt does not assert that the
-- restricted circuit starts with a noncheap product: a product known to
-- occur in its final signal space is enough.
theorem present_product {F T B P g n k r} (l : Linear B)
    (hit : Covers F T B g k) (mem : P g) (bad : ¬B g)
    (z : F (fun _ => false)) (c : Circuit F n P) (out : Sub T P)
    (cost : Pay B r P) : k+1 ≤ r := by
  obtain ⟨D,dl,sub,atD,recD⟩ := hit
  obtain ⟨m,rfl,rest⟩ := spend cost l mem bad
  exact Nat.succ_le_succ (recD z c out (enlarge rest (join_le dl sub atD)))

-- D = B + first gate. K = affine + first gate. The geometric tests
-- supply K's closure in D and identify a second gate on the anchor face Y.
theorem anchored_exit {F T D K Y} (ld : Linear D) (bp : Barrier F T D K)
    (ly : Linear Y) (sub : Sub D Y) (old : Receipt F T Y 2)
    (affine_case : ∀ a b, K a → K b → ¬Y (mul a b) → Covers F T Y (mul a b) 2) :
    Receipt F T D 3 := by
  intro n P r z c out cost
  rcases first c bp.2.1 bp.1 z with all | ⟨a,b,ha,hb,exitK,mem⟩
  · obtain ⟨w,tw,missing⟩ := bp.2.2.1
    exact False.elim (missing (all w (out w tw)))
  have exitD : ¬D (mul a b) := fun h => exitK (bp.2.2.2 a b ha hb h)
  by_cases paid : Y (mul a b)
  · obtain ⟨m,rfl,rest⟩ := spend cost ld mem exitD
    exact Nat.succ_le_succ (old z c out (enlarge rest (join_le ly sub paid)))
  · exact present_product ly (affine_case a b ha hb paid) mem paid z c out (enlarge cost sub)

-- The 8D child may be hot. The 9D parent must be cold and must
-- supply a barrier for every first product that lacks a strong face.
theorem apply_conditional {F T : S} {X : View}
    (base : Sub F X.aff) (nt : ∃ t, T t ∧ ¬X.aff t) (cold : ¬Hot X)
    (cert : ∀ a b, Bottom X a b → Covers F T X.cheap (mul a b) 3 ∨
      ∃ K Y, Barrier F T (join X.cheap (mul a b)) K ∧ Linear Y ∧
        Sub (join X.cheap (mul a b)) Y ∧ Receipt F T Y 2 ∧
        ∀ u v, K u → K v → ¬Y (mul u v) → Covers F T Y (mul u v) 2) :
    Receipt F T X.cheap 4 := by
  apply repair base nt cold
  intro a b bot
  rcases cert a b bot with direct | ⟨K,Y,wall,ly,sub,old,aff⟩
  · exact direct
  · exact ⟨_,linear_join X.lc (mul a b),fun _ t => Or.inl t,in_join X.lc (mul a b),
      anchored_exit (linear_join X.lc (mul a b)) wall ly sub old aff⟩

#print axioms present_product
#print axioms anchored_exit
#print axioms apply_conditional
end Descent
