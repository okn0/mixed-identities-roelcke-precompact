import MixedIdentity

/-!
# From group actions to the mixed-identity theorem

This file states the theorem for an abstract group, potentially acting
nonfaithfully. Oligomorphicity is given literally by finitely many orbit
representatives for each power indexed by Fin n. The conclusion gives a
deletion derivation and hence evaluation to one in every target group,
in particular in the free group evaluated at its distinguished generators.

Only the preceding file and Std are needed.
-/

namespace MixedIdentity

universe u v w

structure GroupData (G : Type v) where
  one : G
  mul : G → G → G
  inv : G → G
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

variable {G : Type v} {X : Type u} {A : Type w} {B : GroupData G}

structure Action (B : GroupData G) (X : Type u) where
  act : G → X → X
  unit : ∀ x, act B.one x = x
  comp : ∀ g h x, act (B.mul g h) x = act g (act h x)

def Action.perm (ρ : Action B X) (g : G) : Perm X where
  act := ρ.act g
  inv := ρ.act (B.inv g)
  left := by intro x; rw [← ρ.comp, B.inv_mul, ρ.unit]
  right := by intro x; rw [← ρ.comp, B.mul_inv, ρ.unit]

/-- Finitely many diagonal orbits in every positive arity. -/
def FiniteOrbits (ρ : Action B X) :=
  ∀ n : Nat, 0 < n → ∃ m : Nat, ∃ rep : Fin m → Fin n → X,
    ∀ t : Fin n → X, ∃ i g, ∀ k, ρ.act g (rep i k) = t k

theorem FiniteOrbits.color {ρ : Action B X} (h : FiniteOrbits ρ) (x₀ : X) :
    Oligomorphic ρ.perm := by
  classical
  intro n
  cases n with
  | zero =>
    refine ⟨1,fun _ => 0,?_⟩
    intro s t hs ht _
    rw [List.length_eq_zero_iff.mp hs,List.length_eq_zero_iff.mp ht]
    exact ⟨B.one,rfl⟩
  | succ n =>
    obtain ⟨m,rep,hr⟩ := h (n+1) (by omega)
    let tuple := fun (s : List X) (i : Fin (n+1)) => s[i.val]?.getD x₀
    let c := fun s => Classical.choose (hr (tuple s))
    have hc (s) : ∃ g, ∀ k, ρ.act g (rep (c s) k) = tuple s k :=
      Classical.choose_spec (hr (tuple s))
    refine ⟨m,c,?_⟩
    intro s t hs ht he
    obtain ⟨g,hg⟩ := hc s
    obtain ⟨k,hk⟩ := hc t
    rw [← he] at hk
    refine ⟨B.mul k (B.inv g),List.ext_getElem (by simp [hs,ht]) ?_⟩
    intro j hj hj'
    let i : Fin (n+1) := ⟨j,by omega⟩
    have hg' : ρ.act g (rep (c s) i) = s[j] := by
      simpa [tuple,i,List.getElem?_eq_getElem,show j < s.length by omega] using hg i
    have hk' : ρ.act k (rep (c s) i) = t[j] := by
      simpa [tuple,i,List.getElem?_eq_getElem,hj'] using hk i
    rw [List.getElem_map]
    change ρ.act (B.mul k (B.inv g)) s[j] = t[j]
    rw [ρ.comp,← hg',← ρ.comp (B.inv g),B.inv_mul,ρ.unit,hk']

-- A concrete syntax for the free product.
inductive Atom (G : Type v) where
  | const (c : G)
  | var (l : Letter)

abbrev Expr (G : Type v) := List (Atom G)

def eraseConstants : Expr G → List Letter
  | [] => []
  | .const _ :: w => eraseConstants w
  | .var l :: w => l :: eraseConstants w

def interpreted (ρ : Action B X) : Expr G → Word X
  | [] => []
  | .const c :: w => .fixed (ρ.perm c) :: interpreted ρ w
  | .var l :: w => .letter l :: interpreted ρ w

def subst (B : GroupData G) (σ : Nat → G) (l : Letter) : G :=
  if l.2 then σ l.1 else B.inv (σ l.1)

def groupEval (B : GroupData G) (σ : Nat → G) : Expr G → G
  | [] => B.one
  | .const c :: w => B.mul (groupEval B σ w) c
  | .var l :: w => B.mul (groupEval B σ w) (subst B σ l)

def contentEval (T : GroupData A) (τ : Nat → A) : List Letter → A
  | [] => T.one
  | l :: w => T.mul (contentEval T τ w) (subst T τ l)

theorem content_interpreted (ρ : Action B X) (w : Expr G) :
    content (interpreted ρ w) = eraseConstants w := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s <;> simp [interpreted,content,eraseConstants,ih]

theorem eval_interpreted (ρ : Action B X) (w : Expr G) (σ : Nat → G) (a : X) :
    eval ρ.perm σ (interpreted ρ w) a = ρ.act (groupEval B σ w) a := by
  induction w generalizing a with
  | nil => exact (ρ.unit _).symm
  | cons s w ih =>
    cases s with
    | const c => rw [interpreted,eval,ih,groupEval,ρ.comp]; rfl
    | var l =>
      rw [interpreted,eval,ih,groupEval,ρ.comp]
      rcases l with ⟨i,_|_⟩ <;> rfl

theorem content_append (T : GroupData A) (τ : Nat → A) (s t : List Letter) :
    contentEval T τ (s ++ t) = T.mul (contentEval T τ t) (contentEval T τ s) := by
  induction s with
  | nil => exact (T.mul_one _).symm
  | cons i s ih => rw [List.cons_append,contentEval,ih,T.assoc,contentEval]

theorem Reduces.trivial {s : List Letter} (h : Reduces s)
    (T : GroupData A) (τ : Nat → A) : contentEval T τ s = T.one := by
  induction h with
  | nil => rfl
  | insert xs ys l _ ih =>
    have he : T.mul (subst T τ (rev l)) (subst T τ l) = T.one := by
      rcases l with ⟨i,_|_⟩
      · exact T.mul_inv _
      · exact T.inv_mul _
    rw [content_append,contentEval,contentEval,T.assoc _ (subst T τ (rev l)),
      he,T.mul_one,← content_append,ih]

/-- Every identity with constants on a group admitting an oligomorphic action
on an infinite set has trivial content, in both deletion and evaluation form. -/
theorem bst (ρ : Action B X) (h : FiniteOrbits ρ) (a : Nat → X) (ha : Injects a)
    (w : Expr G) (law : ∀ σ : Nat → G, groupEval B σ w = B.one) :
    Reduces (eraseConstants w) ∧
      ∀ (T : GroupData A) (τ : Nat → A), contentEval T τ (eraseConstants w) = T.one := by
  have h' : ∀ σ x, eval ρ.perm σ (interpreted ρ w) x = x := by
    intro σ x
    rw [eval_interpreted,law,ρ.unit]
  have hr := mixed_identity (h.color (a 0)) a ha _ h'
  rw [content_interpreted] at hr
  exact ⟨hr,hr.trivial⟩

#print axioms bst

/- A finite basic condition on substitutions can be imposed as well. -/

abbrev Stabilizer (ρ : G → Perm X) (t : List X) :=
  {g : G // ∀ x ∈ t, (ρ g).act x = x}

def restricted (ρ : G → Perm X) (t : List X) (g : Stabilizer ρ t) := ρ g.val

theorem Oligomorphic.stabilizer {ρ : G → Perm X} (h : Oligomorphic ρ) (t : List X) :
    Oligomorphic (restricted ρ t) := by
  intro n
  obtain ⟨m,c,hc⟩ := h (t.length+n)
  refine ⟨m,fun s => c (t++s),?_⟩
  intro a b ha hb he
  obtain ⟨g,hg⟩ := hc (t++a) (t++b) (by simp [ha]) (by simp [hb]) he
  rw [List.map_append] at hg
  obtain ⟨ht,hab⟩ := List.append_inj hg (by simp)
  have hf : ∀ x ∈ t, (ρ g).act x = x :=
    List.map_inj_left.mp (ht.trans (List.map_id t).symm)
  exact ⟨⟨g,hf⟩,hab⟩

def Perm.reverse (p : Perm X) : Perm X := ⟨p.inv,p.act,p.right,p.left⟩

def shift (ρ : G → Perm X) (b : Nat → G) : Word X → Word X
  | [] => []
  | .fixed p :: w => .fixed p :: shift ρ b w
  | .letter (i,true) :: w => .letter (i,true) :: .fixed (ρ (b i)) :: shift ρ b w
  | .letter (i,false) :: w => .fixed (ρ (b i)).reverse :: .letter (i,false) :: shift ρ b w

theorem shift_content (ρ : G → Perm X) (b : Nat → G) (w : Word X) :
    content (shift ρ b w) = content w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    cases s with
    | fixed p => exact ih
    | letter l => rcases l with ⟨i,_|_⟩ <;> simp [content,shift,ih]

theorem shift_eval (ρ : Action B X) (b : Nat → G) (t : List X)
    (σ : Nat → Stabilizer ρ.perm t) (w : Word X) (a : X) :
    eval (restricted ρ.perm t) σ (shift ρ.perm b w) a =
    eval ρ.perm (fun i => B.mul (b i) (σ i).val) w a := by
  induction w generalizing a with
  | nil => rfl
  | cons s w ih =>
    cases s with
    | fixed p => rw [shift,eval,ih,eval]
    | letter l =>
      rcases l with ⟨i,_|_⟩
      · rw [shift,eval,eval,ih,eval]
        congr 1
        change ρ.act (B.inv (σ i).val) (ρ.act (B.inv (b i)) a) =
          ρ.act (B.inv (B.mul (b i) (σ i).val)) a
        apply (ρ.perm (B.mul (b i) (σ i).val)).inj
        change ρ.act (B.mul (b i) (σ i).val) _ = ρ.act (B.mul (b i) (σ i).val) _
        rw [← ρ.comp _ (B.inv (B.mul _ _)),B.mul_inv,ρ.unit,
            ρ.comp,← ρ.comp (σ i).val,B.mul_inv,ρ.unit,← ρ.comp,B.mul_inv,ρ.unit]
      · rw [shift,eval,eval,ih,eval]
        congr 1
        exact (ρ.comp _ _ _).symm

/-- Displace a point of an arbitrary infinite sequence, preserving the images
of any specified finite set under all substitutions, with external constants. -/
theorem local_displacement (ρ : Action B X) (h : FiniteOrbits ρ)
    (a : Nat → X) (ha : Injects a) (w : Word X) (hn : ¬ Reduces (content w))
    (b : Nat → G) (t : List X) :
    ∃ σ : Nat → G, (∀ i, ∀ x ∈ t, ρ.act (σ i) x = ρ.act (b i) x) ∧
      ∃ j, eval ρ.perm σ w (a j) ≠ a j := by
  have ht := (h.color (a 0)).stabilizer t
  have he : ¬ Reduces (content (shift ρ.perm b w)) := by rw [shift_content]; exact hn
  obtain ⟨σ,j,hm⟩ := move_point ht a ha _ he
  rw [shift_eval] at hm
  refine ⟨fun i => B.mul (b i) (σ i).val,?_,j,hm⟩
  intro i x hx
  have hf : ρ.act (σ i).val x = x := (σ i).property x hx
  rw [ρ.comp,hf]

#print axioms local_displacement

end MixedIdentity
