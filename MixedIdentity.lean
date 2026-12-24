import Std

/-!
# Regular mixed words in oligomorphic permutation groups

Self-contained formal proof. The input to a word is read from left to right
(in order of application). Erasing constants yields a list of signed letters.
"Reduces" means that adjacent inverse pairs can be deleted until nothing is left.
The last theorem is the mixed-identity conjecture in this concrete presentation.
-/

namespace MixedIdentity

abbrev Letter := Nat × Bool
def rev (l : Letter) : Letter := (l.1, !l.2)

@[simp] theorem rev_rev (l : Letter) : rev (rev l) = l := by simp [rev]
@[simp] theorem rev_ne (l : Letter) : rev l ≠ l := by
  rcases l with ⟨i, _ | _⟩ <;> simp [rev]

inductive Reduces : List Letter → Prop where
  | nil : Reduces []
  | insert (xs ys : List Letter) (l : Letter) :
      Reduces (xs ++ ys) → Reduces (xs ++ l :: rev l :: ys)

abbrev Diagram := List (Letter × Nat × Nat)

structure Valid (d : Diagram) : Prop where
  symm : ∀ {l x y}, (l,x,y) ∈ d → (rev l,y,x) ∈ d
  order : ∀ {l x y z t}, (l,x,y) ∈ d → (l,z,t) ∈ d → (x < z ↔ y < t)

inductive Path (d : Diagram) : List Letter → Nat → Nat → Prop where
  | nil (x) : Path d [] x x
  | cons {l x y z ls} : (l,x,y) ∈ d → Path d ls y z → Path d (l :: ls) x z

variable {d e : Diagram} {x y z t : Nat} {l : Letter} {ls xs ys : List Letter}

theorem Path.concat (h : Path d xs x y) (k : Path d ys y z) :
    Path d (xs ++ ys) x z := by
  induction h with
  | nil => exact k
  | cons edge _ ih => exact .cons edge (ih k)

theorem Path.split (h : Path d (xs ++ ys) x z) :
    ∃ y, Path d xs x y ∧ Path d ys y z := by
  induction xs generalizing x with
  | nil => exact ⟨x, .nil x, h⟩
  | cons l xs ih =>
    cases h with
    | cons edge rest =>
      obtain ⟨y, p, q⟩ := ih rest
      exact ⟨y, .cons edge p, q⟩

def scaleDiagram (f : Nat → Nat) (d : Diagram) : Diagram :=
  d.map fun p => (p.1, f p.2.1, f p.2.2)

theorem scaled {f : Nat → Nat} :
    (l,x,y) ∈ scaleDiagram f d ↔ ∃ a b, (l,a,b) ∈ d ∧ f a = x ∧ f b = y := by
  simp only [scaleDiagram, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i,a,b⟩, h, rfl, rfl, rfl⟩
    exact ⟨a,b,h,rfl,rfl⟩
  · rintro ⟨a,b,h,rfl,rfl⟩
    exact ⟨(l,a,b),h,rfl,rfl,rfl⟩

theorem Valid.scale (h : Valid d) {f : Nat → Nat}
    (hf : ∀ a b, f a < f b ↔ a < b) : Valid (scaleDiagram f d) := by
  constructor
  · intro l x y hxy
    obtain ⟨a,b,h₁,rfl,rfl⟩ := scaled.mp hxy
    exact scaled.mpr ⟨b,a,h.symm h₁,rfl,rfl⟩
  · intro l x y z t hxy hzt
    obtain ⟨a,b,h₁,rfl,rfl⟩ := scaled.mp hxy
    obtain ⟨c,u,h₂,rfl,rfl⟩ := scaled.mp hzt
    rw [hf, hf, h.order h₁ h₂]

def add (d : Diagram) (l : Letter) (x y : Nat) : Diagram :=
  (l,x,y) :: (rev l,y,x) :: d

theorem Valid.add (h : Valid d)
    (ok : ∀ a b, (l,a,b) ∈ d → (x < a ↔ y < b) ∧ (a < x ↔ b < y)) :
    Valid (MixedIdentity.add d l x y) := by
  have ok' : ∀ a b, (rev l,a,b) ∈ d → (y < a ↔ x < b) ∧ (a < y ↔ b < x) := by
    intro a b hab
    have hr := h.symm hab
    rw [rev_rev] at hr
    exact ⟨(ok b a hr).1.symm,(ok b a hr).2.symm⟩
  constructor
  · intro m i j hij
    simp only [MixedIdentity.add, List.mem_cons, Prod.mk.injEq] at hij ⊢
    rcases hij with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | hh
    · exact .inr (.inl ⟨rfl,rfl,rfl⟩)
    · exact .inl ⟨rev_rev _,rfl,rfl⟩
    · exact .inr (.inr (h.symm hh))
  · intro m i j u v hij huv
    simp only [MixedIdentity.add, List.mem_cons, Prod.mk.injEq] at hij huv
    rcases hij with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | hij
    · rcases huv with ⟨_,rfl,rfl⟩ | ⟨he,_,_⟩ | huv
      · simp
      · exact (rev_ne _ he.symm).elim
      · exact (ok u v huv).1
    · rcases huv with ⟨he,_,_⟩ | ⟨_,rfl,rfl⟩ | huv
      · exact (rev_ne _ he).elim
      · simp
      · exact (ok' u v huv).1
    · rcases huv with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | huv
      · exact (ok i j hij).2
      · exact (ok' i j hij).2
      · exact h.order hij huv

-- Transport of old paths into extended diagrams.
def Carries (d e : Diagram) (f : Nat → Nat) : Prop :=
  ∀ {l a b}, (l,a,b) ∈ d → (l,f a,f b) ∈ e

theorem Path.transport {f : Nat → Nat} (h : Path d ls x y) (c : Carries d e f) :
    Path e ls (f x) (f y) := by
  induction h with
  | nil x => exact .nil _
  | cons edge _ ih => exact .cons (c edge) ih

theorem carries_scale (d : Diagram) (f : Nat → Nat) :
    Carries d (scaleDiagram f d) f :=
  fun h => scaled.mpr ⟨_,_,h,rfl,rfl⟩

theorem Carries.add {f : Nat → Nat} (h : Carries d e f) (l : Letter) (x y : Nat) :
    Carries d (MixedIdentity.add e l x y) f :=
  fun he => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h he))

-- A word with no adjacent inverse pair runs along a line.
def line : List Letter → Diagram
  | [] => []
  | i :: is => add (scaleDiagram Nat.succ (line is)) i 0 1

theorem line_path (ls : List Letter) : Path (line ls) ls 0 ls.length := by
  induction ls with
  | nil => exact .nil 0
  | cons i is ih =>
    exact .cons List.mem_cons_self
      (ih.transport (Carries.add (carries_scale _ Nat.succ) i 0 1))

theorem line_zero (h : (l,x,0) ∈ line ls) : ∃ ts, ls = rev l :: ts := by
  cases ls with
  | nil => simp [line] at h
  | cons i is =>
    simp only [line, add, List.mem_cons, Prod.mk.injEq, scaled] at h
    rcases h with ⟨_,_,he⟩ | ⟨rfl,_,_⟩ | ⟨_,_,_,_,he⟩
    · contradiction
    · exact ⟨is,by simp⟩
    · contradiction

def Simple (ls : List Letter) : Prop :=
  ¬ ∃ xs l ys, ls = xs ++ l :: rev l :: ys

theorem line_valid (hs : Simple ls) : Valid (line ls) := by
  induction ls with
  | nil => constructor <;> intros <;> contradiction
  | cons i is ih =>
    have htail : Simple is := by
      rintro ⟨xs,l,ys,h⟩
      exact hs ⟨i::xs,l,ys,by simp [h]⟩
    apply ((ih htail).scale (f:=Nat.succ) (by intros; omega)).add
    intro a b hab
    obtain ⟨u,v,hu,rfl,rfl⟩ := scaled.mp hab
    have hv : v ≠ 0 := by
      intro hz
      subst v
      obtain ⟨ts, ht⟩ := line_zero hu
      exact hs ⟨[],i,ts,by simp [ht]⟩
    omega

-- Make room for an inverse pair deleted during free reduction.
def gap (a : Nat) : Nat := 2*a+2

def lower (l : Letter) (x : Nat) : Diagram → Nat
  | [] => 0
  | (m,a,b) :: ds =>
    if l = m ∧ a < x then max (gap b) (lower l x ds) else lower l x ds

theorem le_lower (h : (l,z,t) ∈ d) (hz : z < x) : gap t ≤ lower l x d := by
  induction d with
  | nil => contradiction
  | cons p ds ih =>
    obtain ⟨m,a,b⟩ := p
    rcases List.mem_cons.mp h with he | h
    · cases he
      simp [lower,hz]; omega
    · have ht := ih h
      rw [lower]
      split <;> omega

theorem lower_le (h : ∀ a b, (l,a,b) ∈ d → a < x → b < t) :
    lower l x d ≤ 2*t := by
  induction d with
  | nil => simp [lower]
  | cons p ds ih =>
    obtain ⟨m,a,b⟩ := p
    have ht := ih (fun a b h₁ => h a b (List.mem_cons_of_mem _ h₁))
    rw [lower]
    split
    · rename_i hr
      obtain ⟨rfl,ha⟩ := hr
      have hb := h a b List.mem_cons_self ha
      unfold gap
      omega
    · exact ht

theorem Valid.extend (h : Valid d) (l : Letter) (x : Nat) :
    ∃ e y, Valid e ∧ Carries d e gap ∧ (l,gap x,y) ∈ e := by
  classical
  have hs := h.scale (f:=gap) (by unfold gap; intros; omega)
  by_cases hx : ∃ y, (l,x,y) ∈ d
  · obtain ⟨y,hy⟩ := hx
    exact ⟨_,gap y,hs,carries_scale _ _,carries_scale d gap hy⟩
  · refine ⟨MixedIdentity.add (scaleDiagram gap d) l (gap x) (lower l x d + 1),_,
      hs.add ?_,Carries.add (carries_scale _ _) _ _ _,List.mem_cons_self⟩
    intro a b hab
    obtain ⟨u,v,hu,rfl,rfl⟩ := scaled.mp hab
    have hu' : u ≠ x := by
      intro he
      subst u
      exact hx ⟨v,hu⟩
    by_cases hx' : u < x
    · have hv := le_lower hu hx'
      unfold gap at *
      omega
    · have hv : lower l x d ≤ 2*v :=
        lower_le (fun a b he ha => (h.order he hu).mp (by omega))
      unfold gap
      omega

theorem trajectory {ls : List Letter} (hn : ¬ Reduces ls) :
    ∃ d x y, Valid d ∧ Path d ls x y ∧ x ≠ y := by
  classical
  by_cases hc : ∃ xs l ys, ls = xs ++ l :: rev l :: ys
  · obtain ⟨xs,l,ys,hls⟩ := hc
    rw [hls] at hn ⊢
    have hsmall : ¬ Reduces (xs ++ ys) := fun h => hn (.insert xs ys l h)
    obtain ⟨d,x,y,hd,hp,hne⟩ := trajectory hsmall
    obtain ⟨z,h₁,h₂⟩ := hp.split
    obtain ⟨e,t,he,ht,hz⟩ := hd.extend l z
    exact ⟨e,gap x,gap y,he,(h₁.transport ht).concat
      (.cons hz (.cons (he.symm hz) (h₂.transport ht))), by unfold gap; omega⟩
  · have hne : 0 ≠ ls.length := by
      intro h
      have he := List.length_eq_zero_iff.mp h.symm
      exact hn (he ▸ Reduces.nil)
    exact ⟨_,0,ls.length,line_valid hc,line_path ls,hne⟩
termination_by ls.length
decreasing_by simp [hls]; omega

-- Infinite Ramsey theorem for ordered lists of naturals.
abbrev SetN := Nat → Prop
def Large (P : SetN) := ∀ b, ∃ n, b < n ∧ P n
def Sub (P Q : SetN) := ∀ {n}, P n → Q n
def Inc (s : List Nat) := s.Pairwise (· < ·)
def Within (P : SetN) (s : List Nat) := ∀ n ∈ s, P n

variable {P Q R : SetN} {m n : Nat}

theorem Sub.trans (h : Sub P Q) (g : Sub Q R) : Sub P R := fun hn => g (h hn)

theorem Large.tail (h : Large P) (a : Nat) : Large (fun n => P n ∧ a < n) := by
  intro b
  obtain ⟨k,hk,hp⟩ := h (max a b)
  exact ⟨k,by omega,hp,by omega⟩

theorem finite_pigeon (P : SetN) (hp : Large P) (f : Nat → Fin m) :
    ∃ k, Large (fun n => P n ∧ f n = k) := by
  suffices ∀ palette : List (Fin m), ∀ Q : SetN, Large Q → Sub Q P →
      (∀ n, Q n → f n ∈ palette) → ∃ k, Large (fun n => P n ∧ f n = k) from
    this (List.finRange _) P hp (fun h => h) (fun _ _ => List.mem_finRange _)
  intro palette
  induction palette with
  | nil =>
    intro Q hq _ h
    obtain ⟨a,_,ha⟩ := hq 0
    exact (List.not_mem_nil (h a ha)).elim
  | cons k ks ih =>
    intro Q hq hs h
    by_cases h₁ : Large (fun n => P n ∧ f n = k)
    · exact ⟨k,h₁⟩
    · unfold Large at h₁
      obtain ⟨b,hb⟩ := Classical.not_forall.mp h₁
      apply ih _ (hq.tail b) (fun ha => hs ha.1)
      intro a ha
      rcases List.mem_cons.mp (h a ha.1) with he | hm
      · exact (hb ⟨a,ha.2,hs ha.1,he⟩).elim
      · exact hm

def Mono (c : List Nat → Fin m) (n : Nat) (P : SetN) (k : Fin m) :=
  ∀ s, s.length = n → Inc s → Within P s → c s = k

theorem Mono.subset {k : Fin m} {c : List Nat → Fin m} (h : Mono c n P k)
    (g : Sub Q P) : Mono c n Q k := by
  intro s hl hi hw
  exact h s hl hi (fun a ha => g (hw a ha))

structure Pool where
  holds : SetN
  large : Large holds

structure Pick (c : List Nat → Fin m) (n : Nat) (r : Pool) where
  a : Nat
  mem : r.holds a
  next : Pool
  lt : ∀ x, next.holds x → a < x
  sub : Sub next.holds r.holds
  color : Fin m
  mono : Mono (fun s => c (a :: s)) n next.holds color

def chain {c : List Nat → Fin m} (pick : ∀ r, Pick c n r) (r : Pool) : Nat → Pool
  | 0 => r
  | i+1 => (pick (chain pick r i)).next

theorem chain_sub {c : List Nat → Fin m} (pick : ∀ r, Pick c n r) (r : Pool)
    {i j : Nat} (h : i ≤ j) : Sub (chain pick r j).holds (chain pick r i).holds := by
  induction h with
  | refl => exact fun hx => hx
  | step h ih =>
    intro k hk
    exact ih ((pick _).sub hk)

theorem ramsey (n : Nat) (c : List Nat → Fin m) (P : SetN) (hp : Large P) :
    ∃ Q, Large Q ∧ Sub Q P ∧ ∃ k, Mono c n Q k := by
  classical
  induction n generalizing c P with
  | zero =>
    refine ⟨P,hp,fun h => h,c [],?_⟩
    intro s hl _ _
    rw [List.length_eq_zero_iff.mp hl]
  | succ n ih =>
    have make : ∀ r, Nonempty (Pick c n r) := by
      intro r
      obtain ⟨a,_,ha⟩ := r.large 0
      obtain ⟨Q,hq,hsub,k,hm⟩ := ih (fun s => c (a :: s)) _ (r.large.tail a)
      exact ⟨⟨a,ha,⟨Q,hq⟩,fun _ hx => (hsub hx).2,fun hx => (hsub hx).1,k,hm⟩⟩
    let pick := fun r => Classical.choice (make r)
    let r : Pool := ⟨P,hp⟩
    let p i := pick (chain pick r i)
    have later : ∀ i j, i < j → (p i).next.holds (p j).a := by
      intro i j h
      exact chain_sub pick r (i:=i+1) (j:=j) h (p j).mem
    have lt : ∀ i j, i < j → (p i).a < (p j).a :=
      fun i j h => (p i).lt _ (later i j h)
    have lb : ∀ i, i ≤ (p i).a := by
      intro i
      induction i with
      | zero => omega
      | succ i ih => have := lt i (i+1) (by omega); omega
    obtain ⟨k,hk⟩ := finite_pigeon (fun _ => True)
      (fun b => ⟨b+1,by omega, trivial⟩) (fun i => (p i).color)
    let Q := fun a => ∃ i, (p i).a = a ∧ (p i).color = k
    refine ⟨Q,?_,?_,k,?_⟩
    · intro b
      obtain ⟨i,hi,_,he⟩ := hk b
      exact ⟨(p i).a, Nat.lt_of_lt_of_le hi (lb i),i,rfl,he⟩
    · rintro a ⟨i,rfl,_⟩
      exact chain_sub pick r (i:=0) (j:=i) (by omega) (p i).mem
    · intro s hl hi hw
      cases s with
      | nil => simp at hl
      | cons a s =>
        obtain ⟨i,rfl,he⟩ := hw a List.mem_cons_self
        obtain ⟨ha,hs⟩ := List.pairwise_cons.mp hi
        refine Eq.trans ((p i).mono s (by simpa using hl) hs ?_) he
        intro b hb
        obtain ⟨j,rfl,_⟩ := hw b (List.mem_cons_of_mem _ hb)
        have hlt := ha _ hb
        apply later
        by_cases h : j < i
        · have := lt j i h; omega
        · have hne : i ≠ j := by intro hji; subst j; omega
          omega

-- A common subsequence for the finitely many arities.
theorem enumeration (h : Large P) :
    ∃ f : Nat → Nat, (∀ i, P (f i)) ∧ ∀ ⦃i j⦄, i < j → f i < f j := by
  let g := fun b => Classical.choose (h b)
  have hg (b) : b < g b ∧ P (g b) := Classical.choose_spec (h b)
  let f := fun i : Nat => Nat.rec (motive := fun _ => Nat) (g 0) (fun _ k => g k) i
  have hs (i) : f i < f (i+1) ∧ P (f (i+1)) := hg (f i)
  refine ⟨f,?_,?_⟩
  · intro i
    cases i with
    | zero => exact (hg 0).2
    | succ i => exact (hs i).2
  · intro i j hij
    induction hij with
    | refl => exact (hs i).1
    | @step j _ ih => exact Nat.lt_trans ih (hs j).1

universe u v

structure Perm (X : Type u) where
  act : X → X
  inv : X → X
  left : ∀ x, inv (act x) = x
  right : ∀ x, act (inv x) = x

variable {X : Type u} {G : Type v} {ρ : G → Perm X}

def Perm.one : Perm X := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
def Perm.comp (p q : Perm X) : Perm X :=
  ⟨p.act ∘ q.act,q.inv ∘ p.inv,
   by intro a; simp [p.left,q.left],by intro a; simp [p.right,q.right]⟩

theorem Perm.inj (p : Perm X) {a b : X} (h : p.act a = p.act b) : a = b := by
  simpa [p.left] using congrArg p.inv h

/-- Each fixed arity admits a finite coloring refining the orbit partition.
For a group action one may use the orbits themselves as colors. -/
def Oligomorphic (ρ : G → Perm X) : Prop :=
  ∀ n : Nat, ∃ m : Nat, ∃ c : List X → Fin m, ∀ s t, s.length = n → t.length = n →
    c s = c t → ∃ g, s.map (ρ g).act = t

def block (fs : List (Perm X)) (a : Nat → X) (i : Nat) := fs.map (fun f => f.act (a i))
def pack (fs : List (Perm X)) (a : Nat → X) (s : List Nat) := s.flatMap (block fs a)

@[simp] theorem pack_length (fs : List (Perm X)) (a : Nat → X) (s : List Nat) :
    (pack fs a s).length = s.length * fs.length := by
  simp [pack,block,List.length_flatMap,List.map_const',List.sum_replicate_nat]

def UniformOn (ρ : G → Perm X) (fs : List (Perm X)) (a : Nat → X) (P : SetN) (N : Nat) :=
  ∀ s t, Inc s → Inc t → Within P s → Within P t → s.length = t.length →
    s.length ≤ N → ∃ g, (pack fs a s).map (ρ g).act = pack fs a t

theorem thin (h : Oligomorphic ρ) (fs : List (Perm X)) (a : Nat → X) (N : Nat) :
    ∃ P, Large P ∧ UniformOn ρ fs a P N := by
  induction N with
  | zero =>
    obtain ⟨_,c,ht⟩ := h 0
    refine ⟨fun _ => True,fun b => ⟨b+1,by omega,trivial⟩,?_⟩
    intro s t _ _ _ _ hst hs
    have he := List.length_eq_zero_iff.mp (show s.length = 0 by omega)
    have hf := List.length_eq_zero_iff.mp (show t.length = 0 by omega)
    subst s t
    exact ht _ _ (by simp) (by simp) rfl
  | succ n ih =>
    obtain ⟨P,hp,hu⟩ := ih
    obtain ⟨m,c,ht⟩ := h ((n+1)*fs.length)
    obtain ⟨Q,hq,hsub,k,hmono⟩ := ramsey (n+1) (fun s => c (pack fs a s)) P hp
    refine ⟨Q,hq,?_⟩
    intro s t hi hj hw hv hst hs
    by_cases hn : s.length ≤ n
    · exact hu s t hi hj (fun i hh => hsub (hw i hh)) (fun i hh => hsub (hv i hh)) hst hn
    · have ht₁ : s.length = n+1 := by omega
      have ht₂ : t.length = n+1 := by omega
      exact ht _ _ (by simp [ht₁]) (by simp [ht₂])
        ((hmono s ht₁ hi hw).trans (hmono t ht₂ hj hv).symm)

def Uniform (ρ : G → Perm X) (fs : List (Perm X)) (b : Nat → X) (N : Nat) :=
  ∀ s t, Inc s → Inc t → s.length = t.length → s.length ≤ N →
    ∃ g, (pack fs b s).map (ρ g).act = pack fs b t

def Injects {A : Type u} {B : Type v} (f : A → B) := ∀ ⦃x y⦄, f x = f y → x = y

theorem homogenize (h : Oligomorphic ρ) (fs : List (Perm X)) (a : Nat → X)
    (ha : Injects a) (N : Nat) :
    ∃ b, Injects b ∧ (∀ i, ∃ j, b i = a j) ∧ Uniform ρ fs b N := by
  obtain ⟨P,hp,hu⟩ := thin h fs a N
  obtain ⟨f,hf,hlt⟩ := enumeration hp
  have imap (s : List Nat) (hi : Inc s) : Inc (s.map f) :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun h => hlt h) hi)
  have wmap (s : List Nat) : Within P (s.map f) := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact hf j
  refine ⟨a ∘ f,?_,fun i => ⟨f i,rfl⟩,?_⟩
  · intro i j h
    have he : f i = f j := ha h
    by_cases hij : i < j
    · have := hlt hij; omega
    · by_cases hji : j < i
      · have := hlt hji; omega
      · omega
  · intro s t hi hj hst hs
    obtain ⟨g,hg⟩ := hu _ _ (imap s hi) (imap t hj) (wmap s) (wmap t)
      (by simpa using hst) (by simpa using hs)
    simp only [pack,List.flatMap_map] at hg
    exact ⟨g,hg⟩

-- Read off coordinate equations for a whole list of pairs.
variable {fs : List (Perm X)} {b : Nat → X} {N : Nat}

theorem unpack {p : Perm X} {s : List Nat} {f : Nat → Nat}
    (h : (pack fs b s).map p.act = pack fs b (s.map f)) :
    ∀ i ∈ s, ∀ q ∈ fs, p.act (q.act (b i)) = q.act (b (f i)) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [pack, List.map_cons, List.flatMap_cons, List.map_append] at h
    obtain ⟨h₁,h₂⟩ := List.append_inj h (by simp [block])
    simp only [block,List.map_map,Function.comp_def] at h₁
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact List.map_inj_left.mp h₁
    · exact ih h₂ j hj

theorem Uniform.lift (hu : Uniform ρ fs b N) (s : List Nat) (f : Nat → Nat)
    (hi : Inc s) (hj : Inc (s.map f)) (hs : s.length ≤ N) :
    ∃ g, ∀ i ∈ s, ∀ q ∈ fs, (ρ g).act (q.act (b i)) = q.act (b (f i)) := by
  obtain ⟨g,hg⟩ := hu _ _ hi hj (by simp) hs
  exact ⟨g,unpack hg⟩

-- Homogeneity in arity two forces disjointness of distinct blocks.
theorem Uniform.apart (hu : Uniform ρ fs b N) (hb : Injects b) (hn : 2 ≤ N)
    {p q : Perm X} (hp : p ∈ fs) (hq : q ∈ fs) (hxy : x < y) :
    p.act (b x) ≠ q.act (b y) := by
  let f := fun i => if i = y then y+1 else i
  have fx : f x = x := if_neg (by omega)
  have fy : f y = y+1 := if_pos rfl
  obtain ⟨g,hg⟩ := hu.lift [x,y] f (by simp [Inc,hxy]) (by simp [Inc,fx,fy]; omega) hn
  have hx := hg x (by simp) p hp
  have hy := hg y (by simp) q hq
  rw [fx] at hx
  rw [fy] at hy
  intro he
  rw [he] at hx
  have hu' : y = y+1 := hb (q.inj (hx.symm.trans hy))
  omega

theorem Uniform.disjoint (hu : Uniform ρ fs b N) (hb : Injects b) (hn : 2 ≤ N)
    {p q : Perm X} (hp : p ∈ fs) (hq : q ∈ fs) (hxy : x ≠ y) :
    p.act (b x) ≠ q.act (b y) := by
  by_cases h : x < y
  · exact hu.apart hb hn hp hq h
  · exact Ne.symm (hu.apart hb hn hq hp (by omega))

def roof : Diagram → Nat
  | [] => 2
  | (_,a,_) :: ds => max (a+1) (roof ds)

theorem roof_two (d : Diagram) : 2 ≤ roof d := by
  induction d with
  | nil => exact Nat.le_refl _
  | cons p ds ih => obtain ⟨l,a,b⟩ := p; rw [roof]; omega

theorem lt_roof (h : (l,x,y) ∈ d) : x < roof d := by
  induction d with
  | nil => contradiction
  | cons p ds ih =>
    obtain ⟨m,a,b⟩ := p
    rw [roof]
    rcases List.mem_cons.mp h with he | he
    · cases he; omega
    · have := ih he; omega

theorem Valid.unique (h : Valid d) (he : (l,x,y) ∈ d) (hf : (l,x,z) ∈ d) : y = z := by
  have := h.order he hf
  have := h.order hf he
  omega

theorem Valid.realize (h : Valid d) (hu : Uniform ρ fs b (roof d)) (l : Letter) :
    ∃ g, ∀ x y, (l,x,y) ∈ d → ∀ q ∈ fs, (ρ g).act (q.act (b x)) = q.act (b y) := by
  classical
  let dom := fun a => ∃ v, (l,a,v) ∈ d
  let s := (List.range (roof d)).filter (fun a => decide (dom a))
  let f := fun a => if ha : dom a then Classical.choose ha else 0
  have hf : ∀ a ∈ s, (l,a,f a) ∈ d := by
    intro a ha
    have hd : dom a := of_decide_eq_true (List.mem_filter.mp ha).2
    rw [show f a = Classical.choose hd from dif_pos hd]
    exact Classical.choose_spec hd
  have hi : Inc s := List.Pairwise.filter _ List.pairwise_lt_range
  have hj : Inc (s.map f) :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem
      (fun ha hb hlt => (h.order (hf _ ha) (hf _ hb)).mp hlt) hi)
  have hs : s.length ≤ roof d := by
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  obtain ⟨g,hg⟩ := hu.lift s f hi hj hs
  refine ⟨g,?_⟩
  intro x y he
  have hx : x ∈ s := List.mem_filter.mpr
    ⟨List.mem_range.mpr (lt_roof he),decide_eq_true (show dom x from ⟨y,he⟩)⟩
  rw [h.unique he (hf _ hx)]
  exact hg x hx

-- Mixed evaluations.
def signed (ρ : G → Perm X) (σ : Nat → G) (l : Letter) : X → X :=
  if l.2 then (ρ (σ l.1)).act else (ρ (σ l.1)).inv

def Realizes (ρ : G → Perm X) (σ : Nat → G) (d : Diagram)
    (fs : List (Perm X)) (b : Nat → X) :=
  ∀ l x y, (l,x,y) ∈ d → ∀ p ∈ fs, signed ρ σ l (p.act (b x)) = p.act (b y)

theorem Valid.choose (hd : Valid d) (hu : Uniform ρ fs b (roof d)) :
    ∃ σ, Realizes ρ σ d fs b := by
  let σ := fun i => Classical.choose (hd.realize hu (i,true))
  have hσ (i) := Classical.choose_spec (hd.realize hu (i,true))
  refine ⟨σ,?_⟩
  rintro ⟨i,sgn⟩ x y he p hp
  cases sgn with
  | true => exact hσ i x y he p hp
  | false =>
    have he' : ((i,true),y,x) ∈ d := hd.symm he
    have heq : (ρ (σ i)).act (p.act (b y)) = p.act (b x) := hσ i y x he' p hp
    change (ρ (σ i)).inv (p.act (b x)) = p.act (b y)
    rw [← heq, Perm.left]

inductive Step (X : Type u) where
  | fixed (p : Perm X)
  | letter (l : Letter)

abbrev Word (X : Type u) := List (Step X)

def content : Word X → List Letter
  | [] => []
  | .fixed _ :: w => content w
  | .letter l :: w => l :: content w

def eval (ρ : G → Perm X) (σ : Nat → G) : Word X → X → X
  | [], a => a
  | .fixed p :: w, a => eval ρ σ w (p.act a)
  | .letter l :: w, a => eval ρ σ w (signed ρ σ l a)

def coords (p : Perm X) : Word X → List (Perm X)
  | [] => [p]
  | .fixed q :: w => p :: coords (q.comp p) w
  | .letter _ :: w => p :: coords p w

def lastPerm (p : Perm X) : Word X → Perm X
  | [] => p
  | .fixed q :: w => lastPerm (q.comp p) w
  | .letter _ :: w => lastPerm p w

theorem start_mem (p : Perm X) (w : Word X) : p ∈ coords p w := by
  cases w with
  | nil => exact List.mem_cons_self
  | cons s w => cases s <;> exact List.mem_cons_self

theorem end_mem (p : Perm X) (w : Word X) : lastPerm p w ∈ coords p w := by
  induction w generalizing p with
  | nil => exact List.mem_cons_self
  | cons s w ih =>
    cases s with
    | fixed q => exact List.mem_cons_of_mem _ (ih (q.comp p))
    | letter l => exact List.mem_cons_of_mem _ (ih p)

variable {σ : Nat → G}

theorem Realizes.tail {p : Perm X} (h : Realizes ρ σ d (p::fs) b) :
    Realizes ρ σ d fs b :=
  fun l x y he q hq => h l x y he q (List.mem_cons_of_mem _ hq)

theorem follow (w : Word X) (p : Perm X) (h : Realizes ρ σ d (coords p w) b)
    (hp : Path d (content w) x y) :
    eval ρ σ w (p.act (b x)) = (lastPerm p w).act (b y) := by
  induction w generalizing p x with
  | nil => cases hp; rfl
  | cons s w ih =>
    cases s with
    | fixed q => exact ih (q.comp p) (Realizes.tail h) hp
    | letter l =>
      cases hp with
      | @cons _ _ z _ _ he hr =>
        rw [eval,h l x z he p List.mem_cons_self,lastPerm]
        exact ih p (Realizes.tail h) hr

/-- In fact one can move a point of any given injective sequence.
The group providing the variable substitutions need not contain the constants. -/
theorem move_point (h : Oligomorphic ρ) (a : Nat → X) (ha : Injects a)
    (w : Word X) (hn : ¬ Reduces (content w)) :
    ∃ σ i, eval ρ σ w (a i) ≠ a i := by
  obtain ⟨d,x,y,hd,hp,hne⟩ := trajectory hn
  obtain ⟨b,hb,hsub,hu⟩ := homogenize h (coords Perm.one w) a ha (roof d)
  obtain ⟨σ,hσ⟩ := hd.choose hu
  obtain ⟨i,hi⟩ := hsub x
  refine ⟨σ,i,?_⟩
  rw [← hi]
  change eval ρ σ w (Perm.one.act (b x)) ≠ Perm.one.act (b x)
  rw [follow w _ hσ hp]
  exact hu.disjoint hb (roof_two d) (end_mem _ _) (start_mem _ _) (Ne.symm hne)

/-- Bodirsky--Schneider--Thom, Conjecture 1, for all oligomorphic actions. -/
theorem mixed_identity (h : Oligomorphic ρ) (a : Nat → X) (ha : Injects a)
    (w : Word X) (law : ∀ σ x, eval ρ σ w x = x) : Reduces (content w) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨σ,i,hi⟩ := move_point h a ha w hn
  exact hi (law σ (a i))

#print axioms trajectory
#print axioms ramsey
#print axioms move_point
#print axioms mixed_identity

end MixedIdentity
