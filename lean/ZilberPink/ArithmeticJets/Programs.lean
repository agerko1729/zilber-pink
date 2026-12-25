import ZilberPink.ArithmeticJets.Subdivision
import ZilberPink.ArithmeticJets.Circuits
import ZilberPink.KummerFormula
import ZilberPink.ArithmeticJets.Transport

/-!
# Arithmetic operators for programs of loops and permutations

A reading specifies short paths on a conjugate cover. The same
operator approximates the ideal actions of all admissible readings.
-/

namespace ZilberPink.CauchyGate
open FrameConjugate ArithmeticFrame RiemannCover Energy.Characters PathCover Precision
noncomputable section
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {G F : Type} [Group G]

/-- Data at an embedding for reading the specified words. The path
classes and their covering models may differ between embeddings. -/
structure Reading (M : Model P n) (x : M.Ω) (v : F → List M.Ω) (δ : ℝ) (m : ℕ) where
  σ : ℂ ≃+* ℂ
  Y : Plane
  N : Model Y.P n
  c : M.Conjugate σ N
  mark : N.π (c.map x) = Y.w
  g : F → Y.G
  K : Set ℂ
  base : Y.w.val ∈ K
  short : ShortTransport Y.P K δ m
  path : ∀ f, Itinerary K (δ/2) ((v f).map fun a => σ (M.π a).val) (g f).toPath

variable {x : M.Ω} {v : F → List M.Ω} {δ : ℝ} {m : ℕ}

/-- The actual change of deck labels on going around the loop. -/
def Reading.label (R : Reading M x v δ m) (D : Deck M G) (f : F) : G :=
  (deck R.c D).crossing (R.g f).toPath ⟨R.c.map x,R.mark⟩ ⟨R.c.map x,R.mark⟩

variable {s : F → List ℂ}

private theorem mapped (h : ∀ f, (v f).map (fun a => (M.π a).val) = s f)
    (hs : ∀ j z, z ∈ s j → z ∈ Gaussian.field) (σ : ℂ ≃+* ℂ) (hi : σ Complex.I = Complex.I)
    (f : F) : (v f).map (fun a => σ (M.π a).val) = s f := by
  rw [show (v f).map _ = ((v f).map (fun a => (M.π a).val)).map σ
    by rw [List.map_map]; rfl,h]
  have he : ∀ z ∈ s f, σ z = z := fun z hz =>
    DFunLike.congr_fun (LineApprox.fixes_gaussian σ hi) ⟨z,hs f z hz⟩
  exact (List.map_congr_left he).trans (List.map_id' _)

variable [PathConnectedSpace M.Ω]

/-- One admissible conjugate suffices to choose the intermediate
lifts on the original cover. No arithmetic marking is chosen anew
on any of the other conjugates. -/
theorem common_lifts (hs : ∀ j z, z ∈ s j → z ∈ Gaussian.field)
    (σ : ℂ ≃+* ℂ) (hi : σ Complex.I = Complex.I) {Q : Finset ℂ}
    (hP : ∀ z, z ∈ P ↔ σ z ∈ Q) (hQ : ∀ j z, z ∈ s j → z ∉ Q) :
    ∃ v : F → List M.Ω, ∀ f, (v f).map (fun a => (M.π a).val) = s f := by
  have ha (f : F) (z) (hz : z ∈ s f) : z ∈ punctured P := by
    have he : σ z = z := DFunLike.congr_fun (LineApprox.fixes_gaussian σ hi) ⟨z,hs f z hz⟩
    exact fun h => hQ f z hz (he ▸ (hP z).mp h)
  let a (z : ℂ) : M.Ω := if h : z ∈ punctured P then (projects M ⟨z,h⟩).choose
    else Classical.arbitrary _
  refine ⟨fun f => (s f).map a, fun f => ?_⟩
  rw [List.map_map]
  refine (List.map_congr_left ?_).trans (List.map_id' _)
  intro z hz
  change (M.π (a z)).val = z
  simp only [a,dif_pos (ha f z hz)]
  exact congrArg Subtype.val (projects M ⟨z,ha f z hz⟩).choose_spec

/-- Every conjugate with the given orientation and short word
subdivisions realizes a reading of the very same lifted lists. -/
def Reading.ofItinerary (hs : ∀ j z, z ∈ s j → z ∈ Gaussian.field)
    (hv : ∀ f, (v f).map (fun a => (M.π a).val) = s f)
    (σ : ℂ ≃+* ℂ) (hi : σ Complex.I = Complex.I)
    (Y : Plane) {N : Model Y.P n} (c : M.Conjugate σ N) (hm : σ (M.π x).val = Y.w.val)
    {K : Set ℂ} (hb : Y.w.val ∈ K) (hT : ShortTransport Y.P K δ m)
    (g : F → Y.G) (hw : ∀ f, Itinerary K (δ/2) (s f) (g f).toPath) :
    Reading M x v δ m where
  σ := σ
  Y := Y
  N := N
  c := c
  mark := Subtype.ext ((c.proj x).trans hm)
  g := g
  K := K
  base := hb
  short := hT
  path f := by rw [mapped hv hs σ hi]; exact hw f

end
end ZilberPink.CauchyGate

namespace ZilberPink.CauchyGate
open RiemannCover
noncomputable section

/-- A signed loop label or a permutation. The positive sign is true.
Instructions are listed in matrix product order. -/
abbrev Instruction (F I : Type) := (Bool × F) ⊕ Equiv.Perm I

namespace Program
variable {F I : Type}

def flip : Instruction F I → Instruction F I
  | .inl (b,f) => .inl (!b,f)
  | .inr g => .inr g⁻¹

def inverse (s : List (Instruction F I)) := s.reverse.map flip

def letter (e : F → Equiv.Perm I) : Instruction F I → Equiv.Perm I
  | .inl (true,f) => e f
  | .inl (false,f) => (e f)⁻¹
  | .inr g => g

def eval (e : F → Equiv.Perm I) (s : List (Instruction F I)) := (s.map (letter e)).prod

@[simp] theorem length_inverse (s : List (Instruction F I)) : (inverse s).length = s.length :=
  by simp [inverse]

@[simp] theorem letter_flip (e : F → Equiv.Perm I) (a : Instruction F I) :
    letter e (flip a) = (letter e a)⁻¹ := by
  rcases a with ⟨b,f⟩|g
  · cases b <;> simp [flip,letter]
  · rfl

@[simp] theorem eval_nil (e : F → Equiv.Perm I) : eval e [] = 1 := rfl

@[simp] theorem eval_cons (e : F → Equiv.Perm I) (a : Instruction F I)
    (s : List (Instruction F I)) : eval e (a::s) = letter e a * eval e s := by
  simp only [eval,List.map_cons,List.prod_cons]

@[simp] theorem eval_append (e : F → Equiv.Perm I) (s t : List (Instruction F I)) :
    eval e (s++t) = eval e s * eval e t := by simp [eval]

@[simp] theorem eval_inverse (e : F → Equiv.Perm I) (s : List (Instruction F I)) :
    eval e (inverse s) = (eval e s)⁻¹ := by
  induction s with
  | nil => simp [inverse]
  | cons a s ih =>
    have h : inverse (a::s) = inverse s ++ [flip a] := by simp [inverse]
    rw [h,eval_append,ih,eval_cons,eval_nil,mul_one,letter_flip,eval_cons,mul_inv_rev]

variable {P : Finset ℂ} {n : ℕ} {M : Model P n} [PathConnectedSpace M.Ω]

def block (x : M.Ω) (v : F → List M.Ω) : Instruction F I → List (Step M I)
  | .inl (true,f) => walk I x (v f) x
  | .inl (false,f) => walk I x (v f).reverse x
  | .inr g => [.perm g]

/-- Only the vertices and the fixed permutations enter the arithmetic
list. Its target can vary with the itinerary at each conjugate. -/
def expand (x : M.Ω) (v : F → List M.Ω) (s : List (Instruction F I)) :=
  s.flatMap (block x v)

@[simp] theorem expand_cons (x : M.Ω) (v : F → List M.Ω)
    (a : Instruction F I) (s : List (Instruction F I)) :
    expand x v (a::s) = block x v a ++ expand x v s := List.flatMap_cons ..

theorem expand_length (x : M.Ω) (v : F → List M.Ω) (s : List (Instruction F I))
    {k : ℕ} (hv : ∀ f, (v f).length ≤ k) :
    (expand x v s).length ≤ s.length * (k+1) := by
  have hb (a : Instruction F I) : (block x v a).length ≤ k+1 := by
    rcases a with ⟨b,f⟩|g
    · cases b <;> simpa [block] using hv f
    · simp [block]
  induction s with
  | nil => simp [expand]
  | cons a s ih =>
    rw [expand_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm (s.length*(k+1))]
    exact Nat.add_le_add (hb a) ih

theorem expand_centers (x : M.Ω) (v : F → List M.Ω) (s : List (Instruction F I))
    {T : Set ℂ} (hx : (M.π x).val ∈ T) (hv : ∀ f, ∀ a ∈ v f, (M.π a).val ∈ T) :
    ∀ a ∈ expand x v s, a.centers T := by
  intro a ha
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp ha
  rcases j with ⟨b,f⟩|g
  · cases b
    · exact walk_centers hx (fun y hy => hv f y (List.mem_reverse.mp hy)) hx a hj
    · exact walk_centers hx (hv f) hx a hj
  · have : a = Step.perm g := List.mem_singleton.mp hj
    subst a
    exact True.intro

end Program
end
end ZilberPink.CauchyGate

namespace ZilberPink.CauchyGate.Program

open RiemannCover ArithmeticFrame PathCover
noncomputable section
variable {P Q : Finset ℂ} {n : ℕ} {M : Model P n} [PathConnectedSpace M.Ω]
  {N : Model Q n} {σ : ℂ ≃+* ℂ} {G : Type} [Group G] {F I : Type}
  {K : Set ℂ} {δ : ℝ} {z : punctured Q}
  (x : M.Ω) (v : F → List M.Ω) (s : List (Instruction F I))
  (c : M.Conjugate σ N) (D : Deck N G) (ρ : G →* Equiv.Perm I)

/-- Individual estimates for loop labels can be composed in matrix
order, including instructions acting by fixed permutations. -/
theorem follows (e : F → Equiv.Perm I)
    (H : ∀ f, Follows D ρ K δ ((walk I x (v f) x).map (FrameConjugate.step c)) (e f) ∧
      Follows D ρ K δ ((walk I x (v f).reverse x).map (FrameConjugate.step c)) (e f)⁻¹) :
    Follows D ρ K δ ((expand x v s).map (FrameConjugate.step c)) (eval e s) := by
  have hb (a : Instruction F I) :
      Follows D ρ K δ ((block x v a).map (FrameConjugate.step c)) (letter e a) := by
    rcases a with ⟨b,f⟩|g
    · cases b
      · exact (H f).2
      · exact (H f).1
    · exact Follows.perm g
  induction s with
  | nil => exact Follows.nil
  | cons a s ih =>
    rw [expand_cons,List.map_append,eval_cons]
    exact (hb a).append ih

/-- Every conjugate may use its own paths to connect the same
original arithmetic vertices. The inverse list implements the
inverse target, even when individual transports are singular. -/
theorem both (α : F → Path.Homotopic.Quotient z z) (hx : N.π (c.map x) = z)
    (H : ∀ f, Itinerary K (δ/2) ((v f).map (fun a => σ (M.π a).val)) (α f))
    (hz : z.val ∈ K) (hδ : 0 ≤ δ) :
    let e := fun f => ρ (D.crossing (α f) ⟨c.map x,hx⟩ ⟨c.map x,hx⟩)
    Follows D ρ K δ ((expand x v s).map (FrameConjugate.step c)) (eval e s) ∧
      Follows D ρ K δ ((expand x v (inverse s)).map (FrameConjugate.step c)) (eval e s)⁻¹ := by
  let e := fun f => ρ (D.crossing (α f) ⟨c.map x,hx⟩ ⟨c.map x,hx⟩)
  have hf := fun f => (H f).both hz hδ c D ρ x x (v f) hx hx rfl
  refine ⟨follows x v s c D ρ e hf,?_⟩
  simpa only [eval_inverse] using follows x v (inverse s) c D ρ e hf

theorem both_loops (α : F → Loops z) (hx : N.π (c.map x) = z)
    (H : ∀ f, Itinerary K (δ/2) ((v f).map (fun a => σ (M.π a).val)) (α f).toPath)
    (hz : z.val ∈ K) (hδ : 0 ≤ δ) (g : F → G)
    (hg : ∀ f, (N.permutes z (α f) ⟨c.map x,hx⟩).val = D.act (g f)⁻¹ (c.map x)) :
    let e := fun f => ρ (g f)
    Follows D ρ K δ ((expand x v s).map (FrameConjugate.step c)) (eval e s) ∧
      Follows D ρ K δ ((expand x v (inverse s)).map (FrameConjugate.step c)) (eval e s)⁻¹ := by
  have he (f) := D.crossing_loop ⟨c.map x,hx⟩ (α f) (hg f)
  simpa only [he] using both x v s c D ρ (fun f => (α f).toPath) hx H hz hδ

end
end ZilberPink.CauchyGate.Program

namespace ZilberPink.CauchyGate.Program
open FrameConjugate ArithmeticFrame RiemannCover PathCover FrameTaylor
noncomputable section
variable {P T : Finset ℂ} {n : ℕ} {M : Model P n} [PathConnectedSpace M.Ω]
    {G F : Type} [Group G] [Finite G] [Finite F]
    {D : Deck M G} {h : M.IsArithmetic} (A : Frame D h) (x : M.Ω)
    (v : F → List M.Ω) {δ : ℝ} {m : ℕ}

private def signature (L : FieldOfConstants) (D : Deck M G) (R : Reading M x v δ m) :
    (L →+* ℂ) × (F → G) := (R.σ.toRingHom.comp (algebraMap L ℂ),R.label D)

def matrix {I : Type} [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
    (s : List (Instruction F I)) (m d : ℕ) :=
  gate (product A ρ d (m*d) (expand x v s)) (product A ρ d (m*d) (expand x v (inverse s)))

/-- For a fixed field of matrix entries, a reading matters through
its restriction to the field and a finite list of deck labels.
This gives one error constant even for infinitely many readings. -/
theorem uniform_readings (L : FieldOfConstants) [NumberField L]
    (hx : IsAlgebraic ℚ (M.π x).val) (hv : ∀ f, ∀ a ∈ v f, IsAlgebraic ℚ (M.π a).val)
    (hδ : 0 ≤ δ) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
      (s : List (Instruction F I)) (k : ℕ), (expand x v s).length ≤ k →
      (expand x v (inverse s)).length ≤ k → ∀ d
      (V : Matrix (Modes I d ⊕ Modes I d) (Modes I d ⊕ Modes I d) L),
      V.map (algebraMap L ℂ) = matrix A x v ρ s m d →
      (V⁻¹).map (algebraMap L ℂ) = (matrix A x v ρ s m d)⁻¹ →
      ∀ R : Reading M x v δ m,
        let τ := R.σ.toRingHom.comp (algebraMap L ℂ)
        let e := eval (fun f => ρ (R.label D f)) s
        Approx ((1/2:ℝ)^d) (1+cost (C^k)) (ideal d e) (V.map τ) ∧
          Approx ((1/2:ℝ)^d) (1+cost (C^k)) (ideal d e⁻¹) ((V⁻¹).map τ) := by
  classical
  haveI := finite_embeddings L
  let R₀ := Reading M x v δ m
  let a : R₀ → _ := signature x v L D
  let J := Set.range a
  choose r hr using fun j : J => j.property
  obtain ⟨C,hC,H⟩ := simultaneous_gates A (fun j => (r j).c) (fun j => (r j).short)
  refine ⟨C,hC,fun I _ _ ρ s k hs ht d V he hi R => ?_⟩
  let j : J := ⟨a R,Set.mem_range_self R⟩
  let u := r j
  have hp : u.label D = R.label D := congrArg Prod.snd (hr j)
  let τ := R.σ.toRingHom.comp (algebraMap L ℂ)
  have hσ (b : L) : u.σ (b:ℂ) = τ b := DFunLike.congr_fun (congrArg Prod.fst (hr j)) b
  obtain ⟨hz,hw⟩ := both x v s u.c (deck u.c D) ρ (fun f => (u.g f).toPath)
    u.mark u.path u.base hδ
  let e := eval (fun f => ρ (u.label D f)) s
  have hh := H I ρ _ _ (expand_centers x v s hx hv) (expand_centers x v (inverse s) hx hv)
    k hs ht d j e hz hw
  dsimp only
  rw [← hp,lift_map he hσ,lift_map hi hσ]
  exact hh

variable {K : FieldOfConstants} [NumberField K]

/-- A field of matrices with joint growth and short-path error bounds
for all circuits in a fixed alphabet. -/
def Estimates (δ : ℝ) (m b₀ : ℕ) (p t : Finset K) (Q : ℕ) : Prop :=
  ∃ (L : FieldOfConstants) (_ : NumberField L) (hKL : K ≤ L)
    (b : NumberField.FinitePlace L → ℝ) (E : ℝ) (C U : ℝ),
    (∀ v, 1 ≤ b v) ∧ Function.HasFiniteMulSupport b ∧ 0 ≤ E ∧ 0 ≤ C ∧ 1 ≤ U ∧
    let e := (IntermediateField.inclusion hKL).toRingHom
    let S := factors (p.image e) (t.image e)
    ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
      (s : List (Instruction F I)) (d : ℕ),
      let k := s.length * (b₀ + 1)
      ∃ V : Matrix (Modes I d ⊕ Modes I d) (Modes I d ⊕ Modes I d) L,
        V.map (algebraMap L ℂ) = matrix A x v ρ s m d ∧
        (V⁻¹).map (algebraMap L ℂ) = (matrix A x v ρ s m d)⁻¹ ∧ V.det = 1 ∧
        PlaceBounds S b E C (coordinateCost p t) Q k d (m*d) V ∧
        ∀ R : Reading M x v δ m,
          let τ := R.σ.toRingHom.comp (algebraMap L ℂ)
          let e := eval (fun f => ρ (R.label D f)) s
          Approx ((1/2:ℝ)^d) (1+cost (U^k)) (ideal d e) (V.map τ) ∧
            Approx ((1/2:ℝ)^d) (1+cost (U^k)) (ideal d e⁻¹) ((V⁻¹).map τ)

/-- The same algebraic gate works at all readings. Register size does
not enter the cost or the error. The length bound counts each expanded
loop in either direction. -/
theorem bounded_programs {Q : ℕ} {p t : Finset K} (H : TransportBounds A T p t Q)
    (ht : ∀ z ∈ T, IsAlgebraic ℚ z) (hx : (M.π x).val ∈ T)
    (hv : ∀ f, ∀ a ∈ v f, (M.π a).val ∈ T)
    (hδ : 0 ≤ δ) (m : ℕ) {b₀ : ℕ} (hb₀ : ∀ f, (v f).length ≤ b₀) :
    Estimates A x v δ m b₀ p t Q := by
  obtain ⟨L,hL,hKL,b,E,C,hb,hf,hE,hC,hV⟩ := H
  haveI := hL
  obtain ⟨U,hU,hu⟩ := uniform_readings A x v L (ht _ hx) (fun f a h => ht _ (hv f a h)) hδ m
  refine ⟨L,hL,hKL,b,E,C,U,hb,hf,hE,hC,hU,?_⟩
  dsimp only
  intro I _ _ ρ s d
  have hs := expand_length x v s hb₀
  have hi := expand_length x v (inverse s) hb₀
  rw [length_inverse] at hi
  obtain ⟨V,hv',hi',hd,hp⟩ := hV I ρ _ _ (expand_centers x v s hx hv)
    (expand_centers x v (inverse s) hx hv) _ hs hi d (m*d)
  exact ⟨V,hv',hi',hd,hp,hu I ρ s _ hs hi d V hv' hi'⟩

omit [PathConnectedSpace M.Ω] in
/-- Arithmetic realization, simultaneous analytic approximation and
placewise bounds for any level monodromy. The intermediate lifts are
chosen once for all readings of the words. -/
theorem exists_programs (p t : Finset K) (hp : ∀ z ∈ P, ∃ y ∈ p, (y:ℂ) = z)
    (ht : ∀ z ∈ T, ∃ y ∈ t, (y:ℂ) = z) (hu : (T : Set ℂ) ⊆ punctured P)
    (z : punctured P) (hz : z.val ∈ T) (s : F → List ℂ) {b₀ : ℕ}
    (hs : ∀ f y, y ∈ s f → y ∈ Precision.Gaussian.field ∧ y ∈ T)
    (hl : ∀ f, (s f).length ≤ b₀) {r l : ℕ} (hl' : 0 < l)
    (ρ : Loops z →* (Matrix (Fin r) (Fin r) (ZMod (2^l)))ˣ) :
    ∃ (n : ℕ) (N : Model P n) (_ : PathConnectedSpace N.Ω) (h' : N.IsArithmetic)
      (D' : Deck N ρ.range) (u : N.layer z) (A' : Frame D' h') (v' : F → List N.Ω),
      N.HasConjugates ∧ (∀ a, (N.permutes z a u).val = D'.act (ρ.rangeRestrict a)⁻¹ u.val) ∧
      (∀ y, augmentation _ (A'.value y) = 1 ∧ augmentation _ (A'.inverse y) = 1) ∧
      (∀ f, (v' f).map (fun a => (N.π a).val) = s f) ∧
      ∀ δ : ℝ, 0 ≤ δ → ∀ m : ℕ, Estimates A' u.val v' δ m b₀ p t (JetBound.levelCost r l) := by
  obtain ⟨_,N,h',D',u,A',hc,hg,hr,ha,H⟩ := exists_bounded_frame p t hp ht hu hl' ρ
  haveI := hc
  obtain ⟨v,hv⟩ := common_lifts (M:=N) (fun i y h => (hs i y h).1) (RingEquiv.refl ℂ) rfl
    (Q:=P) (fun _ => Iff.rfl) fun i y h => hu (hs i y h).2
  refine ⟨_,N,hc,h',D',u,A',v,hg,hr,ha,hv,fun δ hδ m => ?_⟩
  have ht' (a : ℂ) (ha : a ∈ T) : IsAlgebraic ℚ a := by
    obtain ⟨b,_,rfl⟩ := ht a ha
    exact IsAlgebraic.algHom (algebraMap K ℂ).toRatAlgHom (Algebra.IsAlgebraic.isAlgebraic b)
  refine bounded_programs A' u.val v H ht' ?_ ?_ hδ m ?_
  · rw [u.property]
    exact hz
  · exact fun f a h => (hs f _ (hv f ▸ List.mem_map_of_mem h)).2
  intro f
  simpa only [← hv f,List.length_map] using hl f

end
end ZilberPink.CauchyGate.Program
