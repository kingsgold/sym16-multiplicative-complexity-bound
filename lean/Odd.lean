import Opposite
namespace Descent

-- Give the first product away on another sheet. An unconditional bound
-- of three, or the full conditional receipt together with its base, suffices.
theorem grant_one {F T Y : S} {h : W} (l : Linear Y)
    (status : Receipt F T Y 3 ∨ (Receipt F T Y 2 ∧ (¬Y h → Covers F T Y h 2))) :
    Receipt F T (join Y h) 2 := by
  rcases status with high | ⟨base,paid⟩
  · intro n P r z c out pay
    exact Nat.le_of_succ_le_succ (high z c out (Pay.take pay))
  · by_cases free : Y h
    · exact restrict_receipt (join_le l (fun _ t => t) free) base
    obtain ⟨D,ld,s,mem,done⟩ := paid free
    exact restrict_receipt (join_le ld s mem) done

-- Each second exit may choose its own sheet. The price of h has
-- already been paid on the parent, before this call.
theorem choose_exit {F T D K : S} (l : Linear D) (block : Barrier F T D K)
    (all : ∀ a b, K a → K b → ¬D (mul a b) → Covers F T D (mul a b) 2) :
    Receipt F T D 3 := by
  intro n P r z c out pay
  rcases first c block.2.1 block.1 z with sub | ⟨a,b,ha,hb,miss,mem⟩
  · obtain ⟨t,wt,bad⟩ := block.2.2.1
    exact False.elim (bad (sub _ (out _ wt)))
  · have bad : ¬D (mul a b) := fun h => miss (block.2.2.2 a b ha hb h)
    exact present_product l (all a b ha hb bad) mem bad z c out pay

-- An odd product on the residual sheet is only charged if noncheap there.
theorem odd_branch {F T D Y : S} {g : W} (ly : Linear Y) (sub : Sub D Y)
    (base : Receipt F T Y 2) (paid : ¬Y g → Covers F T Y g 2) :
    Covers F T D g 2 := by
  by_cases h : Y g
  · exact ⟨Y,ly,sub,h,base⟩
  obtain ⟨Z,lz,s,t,r⟩ := paid h
  exact ⟨Z,lz,fun w v => s w (sub w v),t,r⟩

-- Lift the even linear factor to an already paid direction other than p.
theorem even_branch {F T D Y : S} {h g : W} (ly : Linear Y)
    (sub : Sub D (join Y h)) (free : join Y h g)
    (status : Receipt F T Y 3 ∨ (Receipt F T Y 2 ∧ (¬Y h → Covers F T Y h 2))) :
    Covers F T D g 2 :=
  ⟨_,linear_join ly h,sub,free,grant_one ly status⟩

#print axioms grant_one
#print axioms choose_exit
#print axioms odd_branch
#print axioms even_branch
end Descent
