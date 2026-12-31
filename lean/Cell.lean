import Descent
namespace Descent

-- A product-closed barrier inside a larger cheap space. Only products
-- that still belong to B need to be closed in E.
def Barrier (F T B E : S) : Prop :=
  Sub F E ∧ Linear E ∧ (∃ w, T w ∧ ¬E w) ∧
    ∀ a b, E a → E b → B (mul a b) → E (mul a b)

theorem barrier_invariant {F T B E n P} (bp : Barrier F T B E)
    (z : F (fun _ => false)) (c : Circuit F n P) (inside : Sub P B) : Sub P E := by
  obtain ⟨base,lin,_,cross⟩ := bp
  induction c with
  | start => exact base
  | @gate R a b _ prev ha hb ih =>
    have h := ih (fun x hx => inside x (Or.inl hx))
    have g : join R (mul a b) (mul a b) :=
      Or.inr ⟨_,has_zero prev z,by funext i; simp [add]⟩
    exact join_le lin h (cross a b (h a ha) (h b hb) (inside _ g))

theorem cell_obstruction {F T B E n P r} (bp : Barrier F T B E)
    (z : F (fun _ => false)) (c : Circuit F n P) (out : Sub T P)
    (budget : Pay B r P) : 1 ≤ r := by
  cases budget with
  | stop sub =>
    obtain ⟨t,h,bad⟩ := bp.2.2.1
    exact False.elim (bad (barrier_invariant bp z c sub t (out t h)))
  | take _ => omega

-- One charged direction is impossible when every possible first exit
-- from the initial barrier creates a second barrier. The second barrier
-- need not contain the first; both are invariants of the same circuit.
theorem one_obstruction {F T B E n P r} (bp : Barrier F T B E)
    (lb : Linear B)
    (follow : ∀ a b, E a → E b → ¬B (mul a b) → ∃ H, Barrier F T (join B (mul a b)) H)
    (z : F (fun _ => false)) (c : Circuit F n P) (out : Sub T P)
    (budget : Pay B r P) : 2 ≤ r := by
  rcases first c bp.2.1 bp.1 z with sub | ⟨a,b,ha,hb,he,hp⟩
  · obtain ⟨t,ht,hn⟩ := bp.2.2.1
    exact False.elim (hn (sub t (out t ht)))
  have non : ¬B (mul a b) := fun h => he (bp.2.2.2 a b ha hb h)
  obtain ⟨H,next⟩ := follow a b ha hb non
  obtain ⟨k,e,rest⟩ := spend budget lb hp non
  have kpos := cell_obstruction next z c out rest
  omega

-- a,b linear; u,v bits selected independently on each block; c is the
-- linear correction. The last term is constant throughout that block.
theorem block_identity (a b u v c : Bool) :
    (((a ^^ u) && (b ^^ v)) ^^ c) =
    ((a && b) ^^ (c ^^ (a && v) ^^ (b && u)) ^^ (u && v)) := by
  cases a <;> cases b <;> cases u <;> cases v <;> cases c <;> rfl

#print axioms barrier_invariant
#print axioms cell_obstruction
#print axioms one_obstruction
#print axioms block_identity
end Descent
