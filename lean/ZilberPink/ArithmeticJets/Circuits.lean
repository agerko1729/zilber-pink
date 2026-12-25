import ZilberPink.ArithmeticFrameMonomials
import ZilberPink.RiemannArithmeticLoops
import ZilberPink.CauchyJetPaths
import ZilberPink.CauchyJetRelabel
import ZilberPink.CauchyGatePaths
import ZilberPink.FrameConjugateGates
import ZilberPink.ArithmeticJets.Subdivision

/-!
# Following the same lifted paths at several embeddings

Changes of intermediate lifts cancel. Short paths give operator
error bounds for the resulting deck permutations.
-/

namespace ZilberPink.ArithmeticFrame.Deck

open PathCover RiemannCover Path.Homotopic.Quotient
noncomputable section
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G]
    (D : Deck M G) {z w v : punctured P}

/-- The change of labels taking the arrival of the lifted path to the
chosen lift at the target. In particular the arrival is its inverse
applied to the chosen lift. -/
def crossing (α : Path.Homotopic.Quotient z w) (x : M.layer z) (y : M.layer w) : G :=
  (D.transitive (M.S.cover.monodromy α x).val y.val
    ((M.S.cover.monodromy α x).property.trans y.property.symm)).choose

theorem crossing_act (α : Path.Homotopic.Quotient z w) (x : M.layer z) (y : M.layer w) :
    D.act (D.crossing α x y) (M.S.cover.monodromy α x).val = y.val :=
  (D.transitive _ _ ((M.S.cover.monodromy α x).property.trans y.property.symm)).choose_spec

private theorem unique_at {a b : G} {x : M.Ω} (he : D.act a x = D.act b x) : a = b := by
  apply inv_mul_eq_one.mp
  apply D.free _ x
  unfold act at he
  rw [D.mul,← he,← D.mul,inv_mul_cancel,D.one]

theorem crossing_eq {α : Path.Homotopic.Quotient z w} {x : M.layer z} {y : M.layer w} {g : G}
    (he : (M.S.cover.monodromy α x).val = D.act g⁻¹ y.val) : D.crossing α x y = g := by
  refine D.unique_at ((D.crossing_act α x y).trans ?_)
  rw [he]
  unfold act
  rw [← D.mul,mul_inv_cancel,D.one]

@[simp] theorem crossing_refl (x : M.layer z) : D.crossing (refl z) x x = 1 := by
  apply D.crossing_eq
  rw [M.S.cover.monodromy_refl,inv_one,act,D.one]
  rfl

/-- The factor for the later segment acts on the left. -/
theorem crossing_trans (α : Path.Homotopic.Quotient z w) (β : Path.Homotopic.Quotient w v)
    (x : M.layer z) (y : M.layer w) (u : M.layer v) :
    D.crossing (α.trans β) x u = D.crossing β y u * D.crossing α x y := by
  let a := D.crossing α x y
  let b := D.crossing β y u
  let p := M.S.cover.monodromy α x
  have hy : (⟨D.act a p.val,((D.arrow a).proj _).trans p.property⟩ : M.layer w) = y :=
    Subtype.ext (D.crossing_act α x y)
  have he := monodromy_natural M.S.cover M.S.cover (D.arrow a).continuous (D.arrow a).proj β p
  rw [hy] at he
  refine D.unique_at ((D.crossing_act (α.trans β) x u).trans ?_)
  rw [M.S.cover.monodromy_trans_apply,act,D.mul]
  exact ((congrArg (D.act b) he).trans (D.crossing_act β y u)).symm

@[simp] theorem crossing_symm (α : Path.Homotopic.Quotient z w) (x : M.layer z) (y : M.layer w) :
    D.crossing α.symm y x = (D.crossing α x y)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← D.crossing_trans,trans_symm,D.crossing_refl]

/-- Changing the endpoint identifications conjugates the label
change of a based loop. Intermediate choices cancel in composition. -/
theorem crossing_relabel (α : Path.Homotopic.Quotient z w)
    {x x' : M.layer z} {y y' : M.layer w} {a b : G}
    (ha : D.act a x.val = x'.val) (hb : D.act b y.val = y'.val) :
    D.crossing α x' y' = b * D.crossing α x y * a⁻¹ := by
  have he := monodromy_natural M.S.cover M.S.cover (D.arrow a).continuous (D.arrow a).proj α x
  rw [show (⟨(D.arrow a).map x.val,((D.arrow a).proj _).trans x.property⟩ : M.layer z) = x'
    from Subtype.ext ha] at he
  refine D.unique_at ((D.crossing_act α x' y').trans ?_)
  rw [← he,act,← D.mul,inv_mul_cancel_right,D.mul]
  exact ((congrArg (D.act b) (D.crossing_act α x y)).trans hb).symm

theorem crossing_loop (x : M.layer z) (a : Loops z) {g : G}
    (ha : (M.permutes z a x).val = D.act g⁻¹ x.val) : D.crossing a.toPath x x = g :=
  D.crossing_eq ha

end
end ZilberPink.ArithmeticFrame.Deck

namespace ZilberPink.CauchyGate

open RiemannCover ArithmeticFrame FrameTaylor PathCover Path.Homotopic.Quotient
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G]
  {D : Deck M G} {h : M.IsArithmetic} {I : Type} [Fintype I] [DecidableEq I]

private theorem register_apply (ρ : G →* Equiv.Perm I) (a : G) (d : ℕ) (v : Modes I d → ℂ) :
    (register I d (ρ a)).mulVec v = Frame.relabel ρ a v := by
  change (((modes I d (ρ a))⁻¹).permMatrix ℂ).mulVec v = _
  rw [Matrix.permMatrix_mulVec]
  rfl

theorem transport_lifts [Finite G] (A : Frame D h) (ρ : G →* Equiv.Perm I)
    (x y : M.Ω) (a b : G) (d l : ℕ) :
    A.cauchyTransport ρ (D.act a x) (D.act b y) d l * register I d (ρ a) =
      register I d (ρ b) * A.cauchyTransport ρ x y d l := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,register_apply,register_apply]
  exact A.transport_relabel ρ x y a b l v

theorem transport_target [Finite G] (A : Frame D h) (ρ : G →* Equiv.Perm I)
    (x y : M.Ω) (a : G) (d l : ℕ) :
    A.cauchyTransport ρ x (D.act a y) d l = register I d (ρ a) * A.cauchyTransport ρ x y d l := by
  simpa only [show D.act 1 x = x from D.one x,map_one,mul_one] using transport_lifts A ρ x y 1 a d l

/-- The arithmetic step remembers only the lifts. We compare it to
parallel transport along a short path downstairs, which need not lift
to a path between those two lifts. Lists act last entry first. -/
inductive Follows (D : Deck M G) (ρ : G →* Equiv.Perm I) (K : Set ℂ) (δ : ℝ) :
    List (Step M I) → Equiv.Perm I → Prop
  | nil : Follows D ρ K δ [] 1
  | perm (e : Equiv.Perm I) : Follows D ρ K δ [.perm e] e
  | path {z w : punctured P} (x : M.layer z) (y : M.layer w) (η : Path x.val y.val)
      (γ : Path z w) (hw : w.val ∈ K) (hγ : ∀ t, dist (γ t).val w.val ≤ δ) :
      Follows D ρ K δ [.path x.val y.val η] (ρ (D.crossing (mk γ) x y))
  | append {s t : List (Step M I)} {e f : Equiv.Perm I}
      (hs : Follows D ρ K δ s e) (ht : Follows D ρ K δ t f) :
      Follows D ρ K δ (s ++ t) (e*f)

variable [ConnectedSpace M.Ω] [Finite G] {K : Set ℂ} {δ : ℝ} {m : ℕ}

/-- Uniform exponential approximation in the modes, independent of the
register and of the lifts used at intermediate vertices. -/
theorem circuit_products (H : ShortTransport P K δ m) (A : Frame D h) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
      (s : List (Step M I)) (e : Equiv.Perm I), Follows D ρ K δ s e → ∀ d,
      Approx ((1/2:ℝ)^d) (C^s.length) (register I d e) (product A ρ d (m*d) s) := by
  obtain ⟨C,hC,hA⟩ := H n M G D h A
  refine ⟨1+C,le_add_of_nonneg_right hC,fun I _ _ ρ s e hs d => ?_⟩
  have ht : 0 ≤ (1/2:ℝ)^d := by positivity
  have hu : (1/2:ℝ)^d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp (e : Equiv.Perm I) : ‖register I d e‖ ≤ 1 := Matrix.permMatrix_l2_opNorm_le _
  induction hs with
  | nil => simpa [product] using Approx.refl ht hu (hp 1)
  | perm e =>
    simpa [product,Step.actual] using (Approx.refl ht hu (hp e)).mono (le_add_of_nonneg_right hC)
  | append _ _ hs ht =>
    simpa only [List.length_append,pow_add,map_mul,product,List.map_append,List.prod_append] using hs.mul ht
  | path x y η γ hw hγ =>
    let b := M.S.cover.monodromy (mk γ) x
    let a := D.crossing (mk γ) x y
    let L := M.S.cover.liftPath γ x.val (γ.source.trans x.property.symm)
    let τ : Path x.val b.val := ⟨L,M.S.cover.liftPath_zero ..,rfl⟩
    have hτ (t) : M.π (τ t) = γ t :=
      congrFun (M.S.cover.liftPath_lifts γ x.val (γ.source.trans x.property.symm)) t
    have he := hA I ρ x.val b.val τ (by rwa [b.property])
      (by intro t; rw [hτ,b.property]; exact hγ t) d
    have hb : Approx ((1/2:ℝ)^d) (1+C) 1 (A.cauchyTransport ρ x.val b.val d (m*d)) :=
      ⟨ht,hu,le_add_of_nonneg_right hC,by simpa using hp 1,by simpa only [add_sub_cancel_left] using he⟩
    have hf := (Approx.refl ht hu (hp (ρ a))).mul hb
    rw [← transport_target,show D.act a b.val = y.val from D.crossing_act ..] at hf
    simpa only [one_mul,mul_one,List.length_singleton,pow_one,product,List.map_singleton,
      List.prod_singleton,Step.actual] using hf

end
end ZilberPink.CauchyGate

namespace ZilberPink.CauchyGate

open RiemannCover ArithmeticFrame FrameTaylor
noncomputable section
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} [ConnectedSpace M.Ω]
  {G : Type} [Group G] [Finite G] {D : Deck M G} {h : M.IsArithmetic}
  {J : Type} [Finite J] {σ : J → ℂ ≃+* ℂ} {Q : J → Finset ℂ} {N : ∀ j, Model (Q j) n}
  {K : J → Set ℂ} {δ : ℝ} {m : ℕ}

/-- The same two lists give one arithmetic matrix. Its ideal target
at each conjugate can be a different permutation. Only the projected
paths used to compute those permutations need to be short. The
constant is uniform in the register, lists and mode count. -/
theorem simultaneous_gates (A : Frame D h) (c : ∀ j, M.Conjugate (σ j) (N j))
    (H : ∀ j, ShortTransport (Q j) (K j) δ m) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
      (s u : List (Step M I)), (∀ a ∈ s, a.centers {z | IsAlgebraic ℚ z}) →
      (∀ a ∈ u, a.centers {z | IsAlgebraic ℚ z}) → ∀ k, s.length ≤ k → u.length ≤ k →
      ∀ d j (e : Equiv.Perm I),
      Follows (FrameConjugate.deck (c j) D) ρ (K j) δ (s.map (FrameConjugate.step (c j))) e →
      Follows (FrameConjugate.deck (c j) D) ρ (K j) δ (u.map (FrameConjugate.step (c j))) e⁻¹ →
      let U := gate (product A ρ d (m*d) s) (product A ρ d (m*d) u)
      Approx ((1/2:ℝ)^d) (1+cost (C^k)) (ideal d e) (U.map (σ j).toRingHom) ∧
        Approx ((1/2:ℝ)^d) (1+cost (C^k)) (ideal d e⁻¹) (U⁻¹.map (σ j).toRingHom) := by
  letI (j : J) : PathConnectedSpace (N j).Ω := (c j).pathConnected
  choose B hB hp using fun j => circuit_products (H j) (FrameConjugate.frame (c j) A)
  obtain ⟨R,hR⟩ := (Set.finite_range B).bddAbove
  let C := max 1 R
  have hC : 1 ≤ C := le_max_left ..
  refine ⟨C,hC,fun I _ _ ρ s u hs hu k hsk huk d j e he hf => ?_⟩
  have hc : B j ≤ C := (hR ⟨j,rfl⟩).trans (le_max_right ..)
  have hk (t : List (Step M I)) (ht : t.length ≤ k) :
      B j ^ (t.map (FrameConjugate.step (c j))).length ≤ C^k := by
    rw [List.length_map]
    exact (pow_le_pow_left₀ (zero_le_one.trans (hB j)) hc _).trans (pow_le_pow_right₀ hC ht)
  have ha := (hp j I ρ _ _ he d).mono (hk s hsk)
  have hb := (hp j I ρ _ _ hf d).mono (hk u huk)
  have h1 : register I d e * register I d e⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have h2 : register I d e⁻¹ * register I d e = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  obtain ⟨hU,hV⟩ := FrameConjugate.gates (c j) A ρ d (m*d) s u hs hu
  dsimp only
  rw [← hU,← hV]
  simpa only [ideal,inv_inv] using ha.doubled hb h1 h2

end
end ZilberPink.CauchyGate

namespace ZilberPink.CauchyGate

open RiemannCover ArithmeticFrame PathCover Path.Homotopic.Quotient
noncomputable section
variable {P Q : Finset ℂ} {n : ℕ} {M : Model P n} [PathConnectedSpace M.Ω]
  {N : Model Q n} {σ : ℂ ≃+* ℂ} {G : Type} [Group G] {I : Type}

/-- Arithmetic steps through any chosen lifts, in matrix product
order. The intermediate lifts are supplied in chronological order. -/
def walk (I : Type) (x : M.Ω) : List M.Ω → M.Ω → List (Step M I)
  | [],y => [.path x y (PathConnectedSpace.somePath x y)]
  | a::v,y => walk I a v y ++ [.path x a (PathConnectedSpace.somePath x a)]

@[simp] theorem walk_length (x y : M.Ω) (v : List M.Ω) :
    (walk I x v y).length = v.length + 1 := by
  induction v generalizing x <;> simp [walk, *]

theorem walk_centers {T : Set ℂ} {x y : M.Ω} {v : List M.Ω}
    (hx : (M.π x).val ∈ T) (hv : ∀ a ∈ v, (M.π a).val ∈ T) (hy : (M.π y).val ∈ T) :
    ∀ a ∈ walk I x v y, a.centers T := by
  induction v generalizing x with
  | nil => simpa [walk,Step.centers] using And.intro hx hy
  | cons a v ih =>
    have ha := hv a (List.mem_cons_self ..)
    rw [walk,List.forall_mem_append]
    exact ⟨ih ha (fun w hw => hv w (List.mem_cons_of_mem _ hw)),by simpa [Step.centers] using And.intro hx ha⟩

/-- Intermediate lifts cancel at every finite pair of jet lengths.
Changing the initial and final lifts only relabels the register. -/
theorem walk_relabel [Finite G] [Fintype I] [DecidableEq I] {D : Deck M G} {h : M.IsArithmetic}
    (A : Frame D h) (ρ : G →* Equiv.Perm I) (d l : ℕ)
    (x y : M.Ω) (a b : G) {v v' : List M.Ω}
    (hv : v.map M.π = v'.map M.π) :
    product A ρ d l (walk I (D.act a x) v' (D.act b y)) * register I d (ρ a) =
      register I d (ρ b) * product A ρ d l (walk I x v y) := by
  induction v generalizing x a v' with
  | nil =>
    have : v' = [] := List.map_eq_nil_iff.mp hv.symm
    subst v'
    simpa only [walk,product,List.map_singleton,List.prod_singleton,Step.actual] using
      transport_lifts A ρ x y a b d l
  | cons u v ih =>
    cases v' with
    | nil => contradiction
    | cons u' v' =>
      obtain ⟨hu,ht⟩ := List.cons.inj hv
      obtain ⟨g,hg⟩ := D.transitive u u' hu
      change D.act g u = u' at hg
      subst u'
      have he := ih u g ht
      simp only [walk,product,List.map_append,List.map_singleton,List.prod_append,
        List.prod_singleton,Step.actual] at he ⊢
      rw [mul_assoc,transport_lifts,← mul_assoc,he,mul_assoc]

variable {K : Set ℂ} {δ : ℝ} {s : List ℂ}

theorem Itinerary.lifts {z w : punctured P} {α : Path.Homotopic.Quotient z w}
    (hs : Itinerary K δ s α) : ∃ v : List M.Ω, v.map (fun a => (M.π a).val) = s := by
  induction hs with
  | one => exact ⟨[],rfl⟩
  | @cons z y w s β γ hy hγ hs ih =>
    obtain ⟨a,ha⟩ := projects M y
    obtain ⟨v,hv⟩ := ih
    exact ⟨a::v,by rw [List.map_cons,ha,hv]⟩

/-- A valid subdivision at even one conjugate suffices to choose
the entire list of lifts on the original cover. -/
theorem Itinerary.lifts_of_conjugate {z w : punctured Q} {α : Path.Homotopic.Quotient z w}
    (hs : Itinerary K δ (s.map σ) α) (c : M.Conjugate σ N) :
    ∃ v : List M.Ω, v.map (fun a => (M.π a).val) = s := by
  letI := c.pathConnected
  obtain ⟨v,hv⟩ := hs.lifts (M := N)
  refine ⟨v.map c.symm.map,?_⟩
  simpa only [List.map_map,Function.comp_def,c.symm.proj,σ.symm_apply_apply,List.map_id']
    using congrArg (List.map σ.symm) hv

/-- At each conjugate, the path class and the target permutation may
differ. The original arithmetic walk depends only on its vertices. -/
theorem Itinerary.follows {z w : punctured Q} {α : Path.Homotopic.Quotient z w}
    (hs : Itinerary K δ s α) (c : M.Conjugate σ N) (D : Deck N G) (ρ : G →* Equiv.Perm I)
    (x y : M.Ω) (v : List M.Ω) (hx : N.π (c.map x) = z) (hy : N.π (c.map y) = w)
    (hv : v.map (fun a => σ (M.π a).val) = s) :
    Follows D ρ K δ ((walk I x v y).map (FrameConjugate.step c))
      (ρ (D.crossing α ⟨c.map x,hx⟩ ⟨c.map y,hy⟩)) := by
  induction hs generalizing x v with
  | one γ hw hγ =>
    have : v = [] := List.map_eq_nil_iff.mp hv
    subst v
    exact Follows.path ⟨c.map x,hx⟩ ⟨c.map y,hy⟩ _ γ hw hγ
  | @cons z b w s β γ hb hγ hs ih =>
    cases v with
    | nil => contradiction
    | cons a v =>
      obtain ⟨ha,hv⟩ := List.cons.inj hv
      have he : N.π (c.map a) = b := Subtype.ext ((c.proj _).trans ha)
      rw [walk,List.map_append,D.crossing_trans _ _ _ ⟨c.map a,he⟩,map_mul]
      exact (ih a v he hy hv).append (Follows.path ⟨c.map x,hx⟩ ⟨c.map a,he⟩ _ γ hb hγ)

/-- Reversing the vertices and path class supplies the inverse ideal
action. The arithmetic transports themselves need not be invertible. -/
theorem Itinerary.both {z w : punctured Q} {α : Path.Homotopic.Quotient z w}
    (hs : Itinerary K (δ/2) s α) (hz : z.val ∈ K) (hδ : 0 ≤ δ)
    (c : M.Conjugate σ N) (D : Deck N G) (ρ : G →* Equiv.Perm I)
    (x y : M.Ω) (v : List M.Ω) (hx : N.π (c.map x) = z) (hy : N.π (c.map y) = w)
    (hv : v.map (fun a => σ (M.π a).val) = s) :
    let e := ρ (D.crossing α ⟨c.map x,hx⟩ ⟨c.map y,hy⟩)
    Follows D ρ K δ ((walk I x v y).map (FrameConjugate.step c)) e ∧
      Follows D ρ K δ ((walk I y v.reverse x).map (FrameConjugate.step c)) e⁻¹ := by
  refine ⟨(hs.mono (half_le_self hδ)).follows c D ρ x y v hx hy hv,?_⟩
  simpa only [Deck.crossing_symm,map_inv] using
    (hs.symm hz).follows c D ρ y x v.reverse hy hx (by rw [List.map_reverse,hv])

end
end ZilberPink.CauchyGate

namespace ZilberPink.CauchyGate

open RiemannCover ArithmeticFrame PathCover FrameConjugate
noncomputable section
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} [PathConnectedSpace M.Ω]
  {G : Type} [Group G] [Finite G] {D : Deck M G} {h : M.IsArithmetic}
  {J : Type} [Finite J] {σ : J → ℂ ≃+* ℂ} {Q : J → Finset ℂ} {N : ∀ j, Model (Q j) n}
  {K : J → Set ℂ} {δ : ℝ} {m : ℕ}

/-- Forward and reverse walks through one list of arbitrary lifts
approximate the transport of every short subdivision with those
conjugate base vertices. The error is uniform across the chosen
finite family of embeddings, permutation registers and vertex lists. -/
theorem simultaneous_walks (A : Frame D h) (c : ∀ j, M.Conjugate (σ j) (N j))
    (H : ∀ j, ShortTransport (Q j) (K j) δ m) (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
      (x y : M.Ω) (v : List M.Ω), IsAlgebraic ℚ (M.π x).val → IsAlgebraic ℚ (M.π y).val →
      (∀ a ∈ v, IsAlgebraic ℚ (M.π a).val) → ∀ d,
      let U := gate (product A ρ d (m*d) (walk I x v y))
        (product A ρ d (m*d) (walk I y v.reverse x))
      ∀ j (z w : punctured (Q j)) (hx : (N j).π ((c j).map x) = z)
        (hy : (N j).π ((c j).map y) = w) (α : Path.Homotopic.Quotient z w),
        z.val ∈ K j → Itinerary (K j) (δ/2) (v.map fun a => σ j (M.π a).val) α →
        let e := ρ ((deck (c j) D).crossing α ⟨(c j).map x,hx⟩ ⟨(c j).map y,hy⟩)
        let B := 1 + cost (C^(v.length+1))
        Approx ((1/2:ℝ)^d) B (CauchyGate.ideal d e) (U.map (σ j).toRingHom) ∧
          Approx ((1/2:ℝ)^d) B (CauchyGate.ideal d e⁻¹) (U⁻¹.map (σ j).toRingHom) := by
  obtain ⟨C,hC,hg⟩ := simultaneous_gates A c H
  refine ⟨C,hC,fun I _ _ ρ x y v hxa hya hva d => ?_⟩
  dsimp only
  intro j z w hx hy α hz hs
  obtain ⟨he,hf⟩ := hs.both hz hδ (c j) (deck (c j) D) ρ x y v hx hy rfl
  exact hg I ρ _ _ (walk_centers hxa hva hya)
    (walk_centers hya (fun a ha => hva a (List.mem_reverse.mp ha)) hxa)
    (v.length+1) (by simp) (by simp) d j _ he hf

end
end ZilberPink.CauchyGate
