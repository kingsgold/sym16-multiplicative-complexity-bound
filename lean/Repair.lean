import Cell
namespace Descent

-- The budget in each view measures the very same circuit, without choosing
-- a minimal circuit anew after each restriction.
def Receipt (F T B : S) (k : Nat) : Prop :=
  ∀ ⦃n P r⦄, F (fun _ => false) → Circuit F n P → Sub T P → Pay B r P → k ≤ r

theorem from_tree {F T X k} (t : Tree F T X k) : Receipt F T X.cheap k := by
  intro n P r z c out pay
  exact descent t c out z pay

theorem restrict_receipt {F T A B k} (sub : Sub A B) (t : Receipt F T B k) :
    Receipt F T A k := by
  intro n P r z c out pay
  exact t z c out (enlarge pay sub)

theorem obstruction_receipt {F T D E} (h : Barrier F T D E) : Receipt F T D 1 := by
  intro n P r z c out pay
  exact cell_obstruction h z c out pay

-- A charged branch may cite a face, a prior result, or the closure of
-- B extended by a representative of the missed plane. All that is needed
-- is an enclosing linear space D which now contains the actual gate.
def Covers (F T B : S) (g : W) (k : Nat) : Prop :=
  ∃ D, Linear D ∧ Sub B D ∧ D g ∧ Receipt F T D k

theorem missed_plane {F T B E g h} (l : Linear B) (same : join B h g)
    (bad : Barrier F T (join B h) E) : Covers F T B g 1 := by
  exact ⟨_,linear_join l h,fun _ u => Or.inl u,same,obstruction_receipt bad⟩

theorem repair {F T k} {X : View} (base : Sub F X.aff) (nonlinear : ∃ t, T t ∧ ¬X.aff t)
    (cold : ¬Hot X)
    (cover : ∀ a b, Bottom X a b → Covers F T X.cheap (mul a b) k) :
    Receipt F T X.cheap (k+1) := by
  intro n P r z c out pay
  rcases first c X.la base z with all | ⟨a,b,ha,hb,prod,hp⟩
  · obtain ⟨t,ht,nt⟩ := nonlinear
    exact False.elim (nt (all t (out t ht)))
  have h : Bottom X a b := ⟨ha,hb,prod⟩
  obtain ⟨D,ld,incl,free,t⟩ := cover a b h
  obtain ⟨m,rfl,rest⟩ := spend pay X.lc hp (fun q => cold ⟨a,b,h,q⟩)
  exact Nat.succ_le_succ (t z c out (enlarge rest (join_le ld incl free)))

-- A change of basis on one plane, or a translation of its two operands,
-- only changes the product by an affine correction.
theorem plane_swap (a b : Bool) : (a && (a ^^ b)) = (a ^^ (a && b)) := by
  cases a <;> cases b <;> rfl

theorem plane_constants (a b s t : Bool) :
    ((a ^^ s) && (b ^^ t)) = ((a && b) ^^ (a && t) ^^ (b && s) ^^ (s && t)) := by
  cases a <;> cases b <;> cases s <;> cases t <;> rfl

-- One can charge on the parallel face too; if the sum is fixed, the
-- product is either the first bit or identically zero.
theorem parallel_sum (a b : Bool) : (a && b) = (a && !(a ^^ b)) := by
  cases a <;> cases b <;> rfl

structure Complete (F : S) (L : Layers) : Prop where
  high : ∀ X, L 10 X → ¬Hot X
  nine : ∀ X, L 9 X → Receipt F targets X.cheap 4

theorem raise_layer {F L} (geom : Geometry F L) (all : Complete F L)
    (i : Nat) (X : View) (hx : L (i+9) X) : Receipt F targets X.cheap (i+4) := by
  induction i generalizing X with
  | zero => exact all.nine X hx
  | succ i ih =>
    have d : 7 ≤ i+1+9 := by omega
    have cold : ¬Hot X := by
      intro h
      obtain ⟨Y,y,p⟩ := geom.localize _ X (by omega) hx h
      exact all.high Y y p
    refine repair (k:=i+4) (geom.free _ X d hx) (geom.witness _ X d hx) cold ?_
    intro a b h
    obtain ⟨incl,u,next⟩ := geom.cut _ X d hx a b h
    exact ⟨_,(geom.child X a b).lc,incl,u,ih _ next⟩

theorem conditional_bound {F L X n P} (geom : Geometry F L) (all : Complete F L)
    (root : L 16 X) (c : Circuit F n P) (out : Sub targets P)
    (lin : Linear F) (incl : Sub F X.cheap) (t : Sub targets X.cheap)
    (base : ∀ w, F w → ∀ j < 15, mark j w = false) : 26 ≤ n := by
  obtain ⟨r,e,b⟩ := output_cost out t X.lc 15 (by decide) (priced c) lin incl base
  have q := raise_layer geom all 7 X root lin.zero c out b
  rw [e]
  exact Nat.add_le_add_right q 15

#print axioms missed_plane
#print axioms repair
#print axioms plane_swap
#print axioms plane_constants
#print axioms parallel_sum
#print axioms raise_layer
#print axioms conditional_bound
end Descent
