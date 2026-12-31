import Weave
namespace Descent

-- This ticket is for one extension of an eight-cell. It does not
-- assert that the eight-cell has unconditional demand three.
theorem fiber_paid {F T Z K : S} {u : W} (lz : Linear Z)
    (firstWall : Barrier F T (join Z u) K)
    (next : ∀ a b, K a → K b → ¬join Z u (mul a b) →
      ∃ Y E, Linear Y ∧ Sub Z Y ∧ Y u ∧ Barrier F T (join Y (mul a b)) E) :
    Receipt F T (join Z u) 2 := by
  obtain ⟨D,ld,sub,mem,recD⟩ := pair_ticket lz firstWall next
  exact restrict_receipt (join_le ld sub mem) recD

theorem fiber_free {F T Z : S} {u : W} (lz : Linear Z)
    (base : Receipt F T Z 2) (cheap : Z u) :
    Receipt F T (join Z u) 2 :=
  restrict_receipt (join_le lz (fun _ v => v) cheap) base

-- The same restriction must put both products into the same Z + <u>.
-- u need not be a particular gate of the ambient circuit.
theorem fiber_pullback {F T B Z : S} {u h g : W} (lz : Linear Z)
    (inc : Sub B Z) (firstGate : join Z u h) (secondGate : join Z u g)
    (ticket : Receipt F T (join Z u) 2) : Covers F T (join B h) g 2 := by
  have le : Sub (join B h) (join Z u) :=
    join_le (linear_join lz u) (fun w hw => Or.inl (inc w hw)) firstGate
  exact ⟨_,linear_join lz u,le,secondGate,ticket⟩

#print axioms fiber_paid
#print axioms fiber_free
#print axioms fiber_pullback
end Descent
