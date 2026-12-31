import Init

/- Free signals, a gate chain, and an independent proof of the restriction
   rule. The finite-code catalog is external, not imported as an oracle. -/
namespace Descent
abbrev W := Nat → Bool
abbrev S := W → Prop
def add (f g : W) : W := fun x => f x ^^ g x
def mul (f g : W) : W := fun x => f x && g x
def join (A : S) (g : W) : S := fun x => A x ∨ ∃ a, A a ∧ x = add a g
abbrev Sub (A B : S) := ∀ x, A x → B x
structure Linear (A : S) : Prop where
  zero : A (fun _ => false)
  plus : ∀ a b, A a → A b → A (add a b)

theorem join_le {A B : S} {g : W} (b : Linear B) (h : Sub A B) (e : B g) :
    Sub (join A g) B := by
  rintro x (hx | ⟨a, ha, rfl⟩)
  · exact h x hx
  · exact b.plus _ _ (h _ ha) e

theorem in_join {A : S} (l : Linear A) (g : W) : join A g g := by
  exact Or.inr ⟨_, l.zero, by funext x; simp [add]⟩

theorem linear_join {A : S} (l : Linear A) (g : W) : Linear (join A g) := by
  refine ⟨Or.inl l.zero, ?_⟩
  rintro a b (ha | ⟨p, hp, rfl⟩) (hb | ⟨q, hq, rfl⟩)
  · exact Or.inl (l.plus _ _ ha hb)
  · exact Or.inr ⟨_, l.plus _ _ ha hq, by funext x; simp [add]⟩
  · exact Or.inr ⟨_, l.plus _ _ hp hb, by
      funext x; simp only [add]; cases p x <;> cases b x <;> cases g x <;> rfl⟩
  · have e : add (add p g) (add q g) = add p q := by
      funext x; simp only [add]; cases p x <;> cases q x <;> cases g x <;> rfl
    rw [e]; exact Or.inl (l.plus _ _ hp hq)

-- At most n extra columns suffice, not necessarily ANDs.
inductive Pay : S → Nat → S → Prop where
  | stop {A P} : Sub P A → Pay A 0 P
  | take {A P n g} : Pay (join A g) n P → Pay A (n+1) P

theorem enlarge {A B P n} (h : Pay A n P) (s : Sub A B) : Pay B n P := by
  induction h generalizing B with
  | stop sub => exact .stop (fun x hx => s x (sub x hx))
  | @take A P n g _ ih =>
    apply Pay.take (g := g); apply ih
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact Or.inl (s x hx)
    · exact Or.inr ⟨a,s a ha,rfl⟩

theorem append_col {A P n} (h : Pay A n P) (g : W) : Pay A (n+1) (join P g) := by
  induction h with
  | stop s =>
    apply Pay.take (g := g); apply Pay.stop
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact Or.inl (s x hx)
    · exact Or.inr ⟨a,s a ha,rfl⟩
  | take _ ih => exact .take ih

-- Basis exchange: a nonfree signal that becomes free buys a whole gate.
theorem spend {A P n} (h : Pay A n P) (lin : Linear A) {u : W} (hu : P u) (e : ¬A u) :
    ∃ m, n = m+1 ∧ Pay (join A u) m P := by
  induction h with
  | stop sub => exact False.elim (e (sub u hu))
  | @take A P n g prev ih =>
    have lu := linear_join lin u
    by_cases p : join A g u
    · rcases p with p | ⟨x,hx,eq⟩
      · exact False.elim (e p)
      have sym : g = add x u := by rw [eq]; funext t; simp [add]
      exact ⟨n,rfl,enlarge prev (join_le lu (fun _ a => Or.inl a) (Or.inr ⟨x,hx,sym⟩))⟩
    obtain ⟨m,rfl,small⟩ := ih (linear_join lin g) hu p
    have lg := linear_join lu g
    refine ⟨m+1,rfl,Pay.take (g:=g) (enlarge small ?_)⟩
    exact join_le lg (join_le lg (fun _ a => Or.inl (Or.inl a)) (in_join lu g))
      (Or.inl (in_join lin u))

inductive Circuit (F : S) : Nat → S → Prop where
  | start : Circuit F 0 F
  | gate {P a b n} : Circuit F n P → P a → P b → Circuit F (n+1) (join P (mul a b))

theorem priced {F n P} (c : Circuit F n P) : Pay F n P := by
  induction c with
  | start => exact .stop (fun _ e => e)
  | gate _ _ _ ih => exact append_col ih _

theorem has_zero {F n P} (c : Circuit F n P) (z : F (fun _ => false)) : P (fun _ => false) := by
  induction c with
  | start => exact z
  | gate _ _ _ ih => exact Or.inl ih

theorem first {F n P A} (c : Circuit F n P) (l : Linear A) (f : Sub F A)
    (z : F (fun _ => false)) :
    Sub P A ∨ ∃ a b, A a ∧ A b ∧ ¬A (mul a b) ∧ P (mul a b) := by
  induction c with
  | start => exact Or.inl f
  | @gate R a b _ prev ha hb ih =>
    rcases ih with sub | ⟨x,y,hx,hy,ng,g⟩
    · by_cases good : A (mul a b)
      · exact Or.inl (join_le l sub good)
      · exact Or.inr ⟨a,b,sub _ ha,sub _ hb,good,Or.inr ⟨_,has_zero prev z,by funext i; simp [add]⟩⟩
    · exact Or.inr ⟨x,y,hx,hy,ng,Or.inl g⟩

structure View where
  aff : S
  cheap : S
  la : Linear aff
  lc : Linear cheap

-- The two predicates are pulled back to the ambient inputs. For a code X:
-- aff = affine on X, cheap = affine plus a function of Hamming weight on X.
inductive Tree (F T : S) : View → Nat → Prop where
  | leaf {X} : Tree F T X 0
  | restrict {X Y : View} {k} : Sub X.cheap Y.cheap → Tree F T Y k → Tree F T X k
  | split {X : View} {k} (child : W → W → View) : Sub F X.aff → (∃ t, T t ∧ ¬X.aff t) →
      (∀ a b, X.aff a → X.aff b → ¬X.aff (mul a b) →
        ¬X.cheap (mul a b) ∧ Sub X.cheap (child a b).cheap ∧ (child a b).cheap (mul a b)) →
      (∀ a b, X.aff a → X.aff b → ¬X.aff (mul a b) → Tree F T (child a b) k) → Tree F T X (k+1)

theorem descent {F T X k n P r} (tree : Tree F T X k) (c : Circuit F n P)
    (out : Sub T P) (z : F (fun _ => false)) (budget : Pay X.cheap r P) : k ≤ r := by
  induction tree generalizing r with
  | leaf => exact Nat.zero_le _
  | restrict h _ ih => exact ih (enlarge budget h)
  | @split X k child base witness next _ ih =>
    rcases first c X.la base z with sub | ⟨a,b,ha,hb,ng,hg⟩
    · obtain ⟨t,ht,non⟩ := witness; exact False.elim (non (sub _ (out _ ht)))
    obtain ⟨bad,sub,cheap⟩ := next a b ha hb ng
    obtain ⟨m,rfl,left⟩ := spend budget X.lc hg bad
    exact Nat.succ_le_succ (ih a b ha hb ng (enlarge left (join_le (child a b).lc sub cheap)))

-- The first fifteen units are paid by the shared output space, not charged
-- again as separate threshold circuits.
def weight (x : Nat) := ((List.range 16).filter fun j => x.testBit j).length
def th (k : Nat) : W := fun x => decide (k ≤ weight x)
def targets : S := fun w => ∃ k, 1 ≤ k ∧ k ≤ 16 ∧ w = th k
def mark (i : Nat) (w : W) :=
  let b := 2^(i+1)
  w (2*b-1) ^^ w (b-1) ^^ w b ^^ w 0

theorem additive (a b : W) (i : Nat) : mark i (add a b) = (mark i a ^^ mark i b) := by
  simp only [mark, add, Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

set_option maxHeartbeats 1500000 in
theorem unit_marks : ∀ i j : Fin 15, mark i.val (th (j.val+2)) = decide (i.val = j.val) := by
  decide +kernel

theorem output_cost {P Q : S} (out : Sub targets P) (t : Sub targets Q) (lq : Linear Q)
    (i : Nat) (hi : i ≤ 15) {n A} (h : Pay A n P) (la : Linear A) (sub : Sub A Q)
    (vanish : ∀ w, A w → ∀ j < i, mark j w = false) : ∃ m, n = m+i ∧ Pay Q m P := by
  induction i generalizing A n with
  | zero => exact ⟨n,rfl,enlarge h sub⟩
  | succ i ih =>
    have ok : targets (th (i+2)) := ⟨i+2,by omega,by omega,rfl⟩
    have diag (j : Nat) (hj : j < 15) : mark j (th (i+2)) = decide (j = i) :=
      unit_marks ⟨j,hj⟩ ⟨i,by omega⟩
    have non : ¬A (th (i+2)) := by
      intro e
      have z := vanish _ e i (Nat.lt_succ_self i)
      simp [diag i (by omega)] at z
    obtain ⟨m,rfl,paid⟩ := spend h la (out _ ok) non
    have van : ∀ w, join A (th (i+2)) w → ∀ j < i, mark j w = false := by
      rintro w (hw | ⟨a,ha,rfl⟩) j hj
      · exact vanish _ hw _ (by omega)
      · rw [additive, vanish _ ha _ (by omega), diag j (by omega)]
        simp [Nat.ne_of_lt hj]
    obtain ⟨r,e,b⟩ := ih (by omega) paid (linear_join la _) (join_le lq sub (t _ ok)) van
    exact ⟨r,by omega,b⟩

-- This is conditional on a verified tree, NOT a claim that a particular
-- finite external table has been imported into the kernel.
theorem sym16_bound {F X n P k} (c : Circuit F n P) (out : Sub targets P)
    (lin : Linear F) (incl : Sub F X.cheap) (t : Sub targets X.cheap)
    (base : ∀ w, F w → ∀ i < 15, mark i w = false) (tree : Tree F targets X k) :
    15+k ≤ n := by
  obtain ⟨r,e,b⟩ := output_cost out t X.lc 15 (by decide) (priced c) lin incl base
  have := descent tree c out lin.zero b
  omega

-- A 2-flat restriction always has an eligible kernel through the anchor:
-- the two linear factors or their sum annihilate it.
theorem anchor (s t : Bool) : s = false ∨ t = false ∨ (s ^^ t) = false := by
  cases s <;> cases t <;> decide

theorem polar (a b s t u v : Bool) :
    ((a && b) ^^ ((a ^^ s) && (b ^^ t)) ^^ ((a ^^ u) && (b ^^ v)) ^^
     ((a ^^ s ^^ u) && (b ^^ t ^^ v))) = ((s && v) ^^ (u && t)) := by
  cases a <;> cases b <;> cases s <;> cases t <;> cases u <;> cases v <;> rfl

-- In a d-dimensional linear code containing the anchor, a productive
-- product at d>10 would still be productive on some ten-dimensional
-- subcode through the anchor and a pair on which its polar is nonzero.
def Bottom (X : View) (a b : W) := X.aff a ∧ X.aff b ∧ ¬ X.aff (mul a b)
def Hot (X : View) := ∃ a b, Bottom X a b ∧ X.cheap (mul a b)
abbrev Layers := Nat → View → Prop

-- The child operation can be chosen arbitrarily on non-bottom arguments.
structure Geometry (F : S) (L : Layers) where
  child : View → W → W → View
  free : ∀ d X, 7 ≤ d → L d X → Sub F X.aff
  witness : ∀ d X, 7 ≤ d → L d X → ∃ t, targets t ∧ ¬X.aff t
  cut : ∀ d X, 7 ≤ d → L d X → ∀ a b, Bottom X a b →
    Sub X.cheap (child X a b).cheap ∧ (child X a b).cheap (mul a b) ∧ L (d-1) (child X a b)
  localize : ∀ d X, 10 ≤ d → L d X → Hot X → ∃ Y, L 10 Y ∧ Hot Y

structure Catalog (F : S) (L : Layers) : Prop where
  cold : ∀ X, L 10 X → ¬Hot X
  trees : ∀ d X, 7 ≤ d → d < 10 → L d X → Hot X → Tree F targets X (d-6)

theorem induction_wall {F L} (geom : Geometry F L) (verified : Catalog F L)
    (k : Nat) (X : View) (hx : L (k+6) X) : Tree F targets X k := by
  induction k generalizing X with
  | zero => exact .leaf
  | succ k ih =>
    have hd : 7 ≤ k+1+6 := by omega
    by_cases hot : Hot X
    · by_cases small : k+1+6 < 10
      · simpa using verified.trees _ X hd small hx hot
      · obtain ⟨Y,hy,p⟩ := geom.localize _ X (by omega) hx hot
        exact False.elim (verified.cold Y hy p)
    refine Tree.split (geom.child X) (geom.free _ X hd hx) (geom.witness _ X hd hx) ?_ ?_
    · intro a b ha hb nab
      have h : Bottom X a b := ⟨ha,hb,nab⟩
      obtain ⟨s,g,_⟩ := geom.cut _ X hd hx a b h
      exact ⟨fun e => hot ⟨a,b,h,e⟩,s,g⟩
    · intro a b ha hb nab
      exact ih _ (geom.cut _ X hd hx a b ⟨ha,hb,nab⟩).2.2

theorem from_catalog {F L X n P} (geom : Geometry F L) (verified : Catalog F L)
    (root : L 16 X) (c : Circuit F n P) (out : Sub targets P)
    (lin : Linear F) (incl : Sub F X.cheap) (t : Sub targets X.cheap)
    (base : ∀ w, F w → ∀ i < 15, mark i w = false) : 25 ≤ n := by
  exact sym16_bound c out lin incl t base (induction_wall geom verified 10 X root)

#print axioms induction_wall
#print axioms from_catalog
#print axioms spend
#print axioms descent
#print axioms unit_marks
#print axioms sym16_bound
#print axioms anchor
#print axioms polar
end Descent
