import Four
namespace Descent

-- For a given opening h, a different nine-cell Z need only absorb g
-- modulo h. We are not allowed to charge two and also demand all four.
theorem lift_pair {F T B Z : S} {g h : W}
    (lz : Linear Z) (sub : Sub B Z) (mem : join Z h g)
    (high : Receipt F T Z 4) : Covers F T (join B h) g 3 := by
  have inc : Sub (join B h) (join Z h) :=
    join_le (linear_join lz h) (fun w hw => Or.inl (sub w hw)) (in_join lz h)
  refine ⟨_,linear_join lz h,inc,mem,?_⟩
  intro n P r z c out pay
  exact Nat.le_of_succ_le_succ (high z c out (Pay.take pay))

-- On the first nine-cell Y, a free g uses the older bound 3.
-- A nonfree g with a valid projected-plane ticket consumes that ticket.
theorem next_plane {F T B Y : S} {g h : W}
    (ly : Linear Y) (sub : Sub B Y) (inside : Y h) (base : Receipt F T Y 3)
    (paid : ¬Y g → Covers F T Y g 3) : Covers F T (join B h) g 3 := by
  have inc : Sub (join B h) Y := join_le ly sub inside
  by_cases hg : Y g
  · exact ⟨Y,ly,inc,hg,base⟩
  obtain ⟨Z,lz,s,t,r⟩ := paid hg
  exact ⟨Z,lz,fun w hw => s w (inc w hw),t,r⟩

-- The projected plane need not have a ticket if a linear member lifts
-- to an independently strong nine-cell. Choose separately for each g.
theorem parent_ticket {F T B K : S} {h : W} (lb : Linear B)
    (block : Barrier F T (join B h) K)
    (all : ∀ a b, K a → K b → ¬join B h (mul a b) →
      Covers F T (join B h) (mul a b) 3) : Covers F T B h 4 := by
  refine ⟨_,linear_join lb h,fun _ q => Or.inl q,in_join lb h,?_⟩
  intro n P r z c out pay
  rcases first c block.2.1 block.1 z with sub | ⟨a,b,ha,hb,miss,mem⟩
  · obtain ⟨t,wt,bad⟩ := block.2.2.1
    exact False.elim (bad (sub _ (out _ wt)))
  · have bad : ¬ join B h (mul a b) := fun x => miss (block.2.2.2 a b ha hb x)
    exact present_product (linear_join lb h) (all a b ha hb bad) mem bad z c out pay

theorem from_ten {F T : S} {X : View} (base : Sub F X.aff)
    (target : ∃ t, T t ∧ ¬X.aff t) (cold : ¬Hot X)
    (nested : ∀ a b, Bottom X a b → ∃ Y : View,
      Sub X.cheap Y.cheap ∧ Y.cheap (mul a b) ∧ Children F T Y 5) :
    Receipt F T X.cheap 7 := by
  refine renew base target cold ?_
  intro a b bottom
  obtain ⟨Y,sub,free,init,non,hc,proof⟩ := nested a b bottom
  exact ⟨Y,sub,free,renew init non hc proof⟩

#print axioms lift_pair
#print axioms next_plane
#print axioms parent_ticket
#print axioms from_ten
end Descent
