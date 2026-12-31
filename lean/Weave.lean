import Strip
namespace Descent

-- On p+q=0 the value of h=pq is p, while on p+q=1 it vanishes.
-- The other two pairs of sides use h=0/q and h=0/p.
theorem weave_values (p q : Bool) :
    (p = false → (p && q) = false) ∧ (p = true → (p && q) = q) ∧
    (q = false → (p && q) = false) ∧ (q = true → (p && q) = p) ∧
    ((p ^^ q) = false → (p && q) = p) ∧ ((p ^^ q) = true → (p && q) = false) := by
  cases p <;> cases q <;> decide

-- Each of the six sides permits its own second cut.  If no second
-- equation is needed, an eight-cell may keep the first signal for free.
theorem weave_choice {F T B : S} {h g : W}
    (either :
      (∃ Z, Linear Z ∧ Sub B Z ∧ Z h ∧ Z g ∧ Receipt F T Z 2) ∨
      (∃ Z, Linear Z ∧ Sub B Z ∧ join Z h g ∧ Receipt F T Z 3)) :
    Covers F T (join B h) g 2 := by
  rcases either with ⟨Z,lz,inc,cheap,mem,goal⟩ | ⟨Z,lz,inc,mem,goal⟩
  · exact ⟨Z,lz,join_le lz inc cheap,mem,goal⟩
  have sub : Sub (join B h) (join Z h) :=
    join_le (linear_join lz h) (fun w hw => Or.inl (inc w hw)) (in_join lz h)
  exact even_branch lz sub mem (Or.inl goal)

-- This conclusion requires all second exits on every first plane,
-- not just a representative sample or one favorable exit per plane.
theorem weave_four {F T : S} {Y : View} (init : Sub F Y.aff)
    (non : ∃ t, T t ∧ ¬Y.aff t) (cold : ¬Hot Y)
    (planes : ∀ a b, Bottom Y a b →
      Covers F T Y.cheap (mul a b) 3 ∨
      ∃ K, Barrier F T (join Y.cheap (mul a b)) K ∧
        ∀ u v, K u → K v → ¬ join Y.cheap (mul a b) (mul u v) →
          Covers F T (join Y.cheap (mul a b)) (mul u v) 2) :
    Receipt F T Y.cheap 4 := by
  refine repair init non cold ?_
  intro a b bot
  rcases planes a b bot with direct | ⟨K,wall,all⟩
  · exact direct
  · exact cap_cover Y.lc wall all

#print axioms weave_values
#print axioms weave_choice
#print axioms weave_four
end Descent
