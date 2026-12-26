import ZilberPink.CharacterConjugation
import ZilberPink.HodgePatchesPoles
import ZilberPink.PeriodRationalCandidates
import ZilberPink.RiemannArithmeticLoops
import ZilberPink.RiemannArithmeticProfinite
import ZilberPink.RiemannMomentConjugacy
import ZilberPink.RiemannMomentConstructible

/-!
# Transport on a finite covering with labeled sheets

Record moment equations and every sheet over the mark. Lifting the square swept
out by a fiber loop identifies its two permutations.
-/

namespace ZilberPink.RiemannCover.Moments
open Set Function AffineTest Coordinates
open Fuchsian.Infinitesimal.Equations.Filtered.Exceptional (deleted)
open private all_scalar some_rows from ZilberPink.RiemannMomentConstructible
noncomputable section
variable {q l n m d : ℕ}

private theorem test_good_variable {J : Type} [Finite J]
    (s : Fin l → Fin q) (b : Fin q → J) (a : Fin (width n m) → J) :
    Test {u | u ∘ a ∈ Good d (deleted s (u ∘ b))} := by
  apply all_scalar
  let t : J ⊕ Unit := Sum.inr ()
  have h : Test {v : J ⊕ Unit → ℂ | ∃ y : Rows d n ℂ, Presents (v ∘ Sum.inl ∘ a) (v t) y} :=
    some_rows (test_presents (Sum.inl ∘ Sum.inl ∘ a) (Sum.inl t) (fun i j => Sum.inr (i, j)))
  have hp : Test {v : J ⊕ Unit → ℂ | ∃ i, v (.inl (b (s i))) = v t} :=
    Test.exists' fun i => Test.eq (Expression.proj _) (Expression.proj t)
  convert hp.union h using 1
  ext v
  simp only [mem_setOf_eq, mem_union, deleted, Finset.mem_image, Finset.mem_univ, true_and, comp_apply, imp_iff_not_or, not_not]
  rfl

theorem deleted_map_iff (s : Fin l → Fin q) (v : Vec q) (σ : ℂ ≃+* ℂ) (z : ℂ) :
    z ∈ deleted s v ↔ σ z ∈ deleted s (σ ∘ v) := by
  simp only [deleted, Finset.mem_image, comp_apply, σ.injective.eq_iff]

abbrev Labels (n m : ℕ) (B : Type) := Fin (width n m) ⊕ (B × Fin n)

variable {B : Type} (s : Fin l → Fin q) (w : Vec q → ℂ)

def labeledData (d n m : ℕ) (B : Type) : Set (Fin q ⊕ Labels n m B → ℂ) :=
  {u | let v := u ∘ Sum.inl
       let a := u ∘ Sum.inr ∘ Sum.inl
       a ∈ Good d (deleted s v) ∧ ∀ i : B, Satisfies a (w v) (fun j => u (.inr (.inr (i, j))))}

theorem labeledData_test [Finite B] (hw : Expression w) : Test (labeledData s w d n m B) := by
  let J := Fin q ⊕ Labels n m B
  refine (test_good_variable s Sum.inl (Sum.inr ∘ Sum.inl)).inter (Test.forall' fun i => Test.forall' fun k => ?_)
  have hm : Expression (fun u : J → ℂ => w (u ∘ Sum.inl)) := by
    obtain ⟨p, hp⟩ := hw
    simp only [hp]
    exact Expression.polynomial (fun _ => Expression.proj _) p
  have hv (e : Entry n) : Expression (fun u : J → ℂ =>
      value (u ∘ Sum.inr ∘ Sum.inl) e (w (u ∘ Sum.inl)) (u (.inr (.inr (i, k))))) :=
    expression_value (fun _ => Expression.proj _) hm (Expression.proj _) e
  exact (Test.eq (hv _) (Expression.const 0)).inter
    (Test.forall' fun j => Test.eq (hv _) ((Expression.proj _).mul (hv _)))

theorem labeledData_stable (hw : ∀ σ : ArithmeticAut, ∀ v, w (σ ∘ v) = σ (w v))
    (σ : ArithmeticAut) (u : Fin q ⊕ Labels n m B → ℂ) (hu : u ∈ labeledData s w d n m B) :
    σ ∘ u ∈ labeledData s w d n m B := by
  let a : Base d n m (deleted s (u ∘ Sum.inl)) := ⟨_, hu.1⟩
  let f := σ.toRingEquiv
  refine ⟨good_transform f (deleted_map_iff s _ f) hu.1, fun i => ?_⟩
  change Satisfies (f ∘ a.val) (w (σ ∘ (u ∘ Sum.inl))) (f ∘ (fun j => u (.inr (.inr (i, j)))))
  rw [hw]
  exact (transform_satisfies a f _ _).mpr (hu.2 i)

end
end ZilberPink.RiemannCover.Moments

/-!
## One pointed moment cover detects a whole finite quotient
-/

namespace ZilberPink.RiemannCover
open Function Set Filter Trace PathCover
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {w : punctured P}

theorem Presentations.quotient {good : ∀ {n}, Model P n → Prop} (h : Presentations P good)
    (w : punctured P) (N : FiniteIndexNormalSubgroup (Loops w)) :
    ∃ (n : ℕ) (M : Model P n) (t : M.layer w), good M ∧ PathConnectedSpace M.Ω ∧
      ∀ (a : Loops w) (u : Completed w), M.permutes w a t = M.turn w u t →
        (eta _ a).val N = u.val N := by
  obtain ⟨n, M, t, hM, hc, ht⟩ := h.realize w N
  refine ⟨n, M, t, hM, hc, fun a u ha => ?_⟩
  let d := ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of (Loops w))
  let k := ((ProfiniteGrp.limitCone d).π.app N).hom
  haveI : Finite (d.obj N) := inferInstanceAs (Finite (Loops w ⧸ N.toSubgroup))
  have h₁ := (M.continuous_turn w t).continuousAt.eventually ((isOpen_discrete {M.turn w u t}).eventually_mem rfl)
  have h₂ := k.continuous_toFun.continuousAt.eventually ((isOpen_discrete {k u}).eventually_mem rfl)
  obtain ⟨_,⟨hb, hk⟩,⟨b, rfl⟩⟩ := mem_closure_iff_nhds.mp (dense_eta (Loops w) u) _ (h₁.and h₂)
  change M.turn w (eta _ b) t = M.turn w u t at hb
  rw [M.turn_eta] at hb
  exact ((ht a b).mp (ha.trans hb.symm)).trans hk

theorem Moments.quotient (w : punctured P) (N : FiniteIndexNormalSubgroup (Loops w)) :
    ∃ (n : ℕ) (M : Model P n) (t : M.layer w),
      (∃ (d m : ℕ) (a : Moments.Base d n m P), range M.F.pos = Moments.locus a) ∧
      PathConnectedSpace M.Ω ∧ ∀ (a : Loops w) (u : Completed w),
        M.permutes w a t = M.turn w u t → (eta _ a).val N = u.val N := by
  let good {n : ℕ} (M : Model P n) := ∃ (d m : ℕ) (a : Moments.Base d n m P), range M.F.pos = Moments.locus a
  have hp : Presentations P good := by
    intro Ω _ _ _ π S
    obtain ⟨n, m, a, e, he⟩ := Moments.exists_presentation S
    exact ⟨n, Moments.coordinates a S e he, S.degree, m, a, Moments.range_pos a S e he⟩
  exact hp.quotient w N

theorem Moments.finite_quotient (C : baseAut w → Prop) (f : Loops w → Loops w)
    (N : FiniteIndexNormalSubgroup (Loops w))
    (h : ∀ {d n m : ℕ} (a : Moments.Base d n m P) (M : Model P n) [PathConnectedSpace M.Ω],
      range M.F.pos = Moments.locus a → ∀ j : M.layer w, ∃ σ : baseAut w, C σ ∧
        ∀ b, M.permutes w (f b) j = M.turn w (profiniteAction w σ (eta _ b)) j) :
    ∃ σ : baseAut w, C σ ∧ ∀ b, (eta _ (f b)).val N = (profiniteAction w σ (eta _ b)).val N := by
  obtain ⟨n, M, j,⟨d, m, a, ha⟩, hc, ht⟩ := Moments.quotient w N
  letI := hc
  obtain ⟨σ, hσ, he⟩ := h a M ha j
  exact ⟨σ, hσ, fun b => ht _ _ (he b)⟩

end
end ZilberPink.RiemannCover

/-!
## Moving fiber loops and the four edges of a covering square
-/

namespace ZilberPink.Energy.Characters.Family
open unitInterval
noncomputable section

variable {B : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q) {x : B}

theorem moving_loop_action (γ : Path x x) (α : D.Loop x) :
    ∃ (v : ∀ t : I, D.Loop (γ t)) (β : D.Loop x),
      Continuous (fun p : I × I => (v p.1 p.2).val) ∧
      (∀ t, (v 0 t).val = (α t).val) ∧ (∀ t, (v 1 t).val = (β t).val) ∧
      D.action x (.fromPath (.mk γ)) (.fromPath (.mk α)) = .fromPath (.mk β) := by
  obtain ⟨v, hv, h₀⟩ := D.moving_loops γ α
  let β := D.rebase γ.target (v 1)
  have h₁ t : (v 1 t).val = (β t).val := (D.rebase_val γ.target (v 1) t).symm
  refine ⟨v, β, hv, h₀, h₁, D.injective_vertical x ?_⟩
  let F : C(I × I, D.Tube) :=
    ⟨fun p => ⟨(γ p.1,(v p.1 p.2).val),(v p.1 p.2).2⟩,
      ((γ.continuous.comp continuous_fst).prodMk hv).subtype_mk _⟩
  have h := commute_square (α := α.map (D.inclusion x).continuous)
    (β := β.map (D.inclusion x).continuous) (δ := γ.map D.mark.continuous) F
    (fun t => Subtype.ext (Prod.ext γ.source (h₀ t)))
    (fun t => Subtype.ext (Prod.ext γ.target (h₁ t)))
    (fun t => Subtype.ext (Prod.ext rfl (congrArg Subtype.val (v t).source)))
    (fun t => Subtype.ext (Prod.ext rfl (congrArg Subtype.val (v t).target)))
  exact ((D.splitExact x).conjugation_val _ _).trans (eq_mul_inv_iff_mul_eq.mpr h.symm).symm

end
end ZilberPink.Energy.Characters.Family

namespace ZilberPink.RiemannCover.Moments
open Function Set unitInterval PathCover Coordinates
noncomputable section
variable {n d m : ℕ} (L : Family (I × I) d n m)

/-- Given continuous roots on the four sides of a square, agreement
at three corners forces agreement at the fourth. -/
theorem Family.fourth_corner (a b u v : C(I, Vec n))
    (ha : ∀ t, ((0, t), a t) ∈ L.set) (hb : ∀ t, ((1, t), b t) ∈ L.set)
    (hu : ∀ t, ((t, 0), u t) ∈ L.set) (hv : ∀ t, ((t, 1), v t) ∈ L.set)
    (h₀ : a 0 = u 0) (h₁ : a 1 = v 0) (h₂ : u 1 = b 0) : b 1 = v 1 := by
  let A : C(I, L.Total) := ⟨fun t => ⟨((0, t), a t), ha t⟩, by fun_prop⟩
  let H := ContinuousMap.id (I × I)
  let W := L.cover.liftHomotopy H A (fun _ => rfl)
  have wp t : L.proj (W t) = t := congrFun (L.cover.liftHomotopy_lifts H A (fun _ => rfl)) t
  have wa t : W (0, t) = A t := L.cover.liftHomotopy_zero H A (fun _ => rfl) t
  have edge (f : C(I, I × I)) (y : C(I, Vec n)) (hy : ∀ t, (f t, y t) ∈ L.set)
      (hs : L.v (W (f 0)) = y 0) : L.v (W (f 1)) = y 1 := by
    let Y : C(I, L.Total) := ⟨fun t => ⟨(f t, y t), hy t⟩, by fun_prop⟩
    have h := L.cover.eq_of_comp_eq (W.continuous.comp f.continuous) Y.continuous
      (funext fun t => wp (f t)) 0 (Subtype.ext (Prod.ext (wp (f 0)) hs))
    exact congrArg L.v (congrFun h 1)
  have eu := edge ⟨fun t => (t, 0), by fun_prop⟩ u hu ((congrArg L.v (wa 0)).trans h₀)
  have ev := edge ⟨fun t => (t, 1), by fun_prop⟩ v hv ((congrArg L.v (wa 1)).trans h₁)
  exact (edge ⟨fun t => (1, t), by fun_prop⟩ b hb (eu.trans h₂)).symm.trans ev

variable {P : Finset ℂ} {w : punctured P} {a : Base d n m P} {M : Model P n}

theorem loop_roots (hM : range M.F.pos = locus a) (α : Path w w) (j : M.layer w) :
    ∃ u : C(I, Vec n), (∀ t, Satisfies a.val (α t).val (u t)) ∧
      u 0 = M.F.v j.val ∧ u 1 = M.F.v (M.permutes w (.fromPath (.mk α)) j).val := by
  let p := M.S.cover.liftPath α.toContinuousMap j.val (α.source.trans j.property.symm)
  have hp t : M.π (p t) = α t := congrFun (M.S.cover.liftPath_lifts ..) t
  let u : C(I, Vec n) := ⟨M.F.v ∘ p,(continuous_pi fun k => (M.F.controlled k).continuous).comp p.continuous⟩
  refine ⟨u, fun t => ?_, congrArg M.F.v (M.S.cover.liftPath_zero ..), rfl⟩
  have h : M.F.pos (p t) ∈ locus a := hM ▸ mem_range_self (p t)
  rw [← hp]
  exact h.2

end
end ZilberPink.RiemannCover.Moments

/-!
## Transport of a labeled moment cover

Transport along the section carries the original loop to its conjugate
by the section loop. Expressing the returned permutations in the original
coordinates uses the inverse field automorphism
-/

namespace ZilberPink.Energy.Characters.Family

open Function Set unitInterval PathCover Coordinates Trace RiemannCover
noncomputable section
variable {B : Type} [TopologicalSpace B] {q d n m : ℕ} (D : Family B q) {x : B}
local notation "w" => Plane.w (D.X x)
variable {a : Moments.Base d n m (D.X x).P} {M : Model (D.X x).P n}

theorem moment_transport (γ : Path x x) (hM : range M.F.pos = Moments.locus a)
    (A : C(I, Moments.Param n m)) (hg : ∀ t, A t ∈ Moments.Good d (D.X (γ t)).P)
    (φ : baseAut w) (h₀ : A 0 = a.val) (h₁ : A 1 = φ.val ∘ a.val)
    (hu : ∀ j : M.layer w, ∃ u : C(I, Vec n), (∀ t, Moments.Satisfies (A t) (D.X (γ t)).w.val (u t)) ∧
      u 0 = M.F.v j.val ∧ u 1 = φ.val ∘ M.F.v j.val)
    (j : M.layer w) (b : Loops w) :
    M.permutes w (D.action x (FundamentalGroup.fromPath (.mk γ))⁻¹ b) j =
      M.turn w (profiniteAction w φ⁻¹ (eta _ b)) j := by
  let g : FundamentalGroup B x := .fromPath (.mk γ)
  let z := D.action x g⁻¹ b
  obtain ⟨α, hα⟩ := Path.Homotopic.Quotient.mk_surjective z.toPath
  change FundamentalGroup.fromPath (.mk α) = z at hα
  obtain ⟨v, β, hv, hl, hr, hb⟩ := D.moving_loop_action γ α
  have hβ : FundamentalGroup.fromPath (.mk β) = b := by
    rw [← hb, hα]
    change D.action x g (D.action x g⁻¹ b) = b
    rw [map_inv]
    exact (D.action x g).apply_symm_apply b
  let c := Moments.transform a φ.val φ.property.2
  let e := Homeomorph.refl (Moments.plane c).Total
  let N := Model.of (Moments.coordinates c (Moments.sheets c) e (fun _ => rfl))
  have hN : range N.F.pos = Moments.locus c := Moments.range_pos c (Moments.sheets c) e (fun _ => rfl)
  have he : M.Conjugate φ.val N := by
    unfold Model.Conjugate
    rw [hM, hN]
    exact Moments.transform_locus a φ.val φ.property.2
  let k := he.lift φ.property.1
  have hk (i : M.layer w) : N.F.v (k i).val = φ.val ∘ M.F.v i.val :=
    congrArg Fin.tail (he.pos i.val)
  let i := M.permutes w z j
  obtain ⟨l, hL, l₀, l₁⟩ := Moments.loop_roots hM α j
  obtain ⟨r, hR, r₀, r₁⟩ := Moments.loop_roots hN β (k j)
  rw [hα] at l₁
  rw [hβ] at r₁
  obtain ⟨s, hs, s₀, s₁⟩ := hu j
  obtain ⟨t, ht, t₀, t₁⟩ := hu i
  let F : Moments.Family (I × I) d n m :=
    ⟨⟨fun p => (A p.1,(v p.1 p.2).val),(A.continuous.comp continuous_fst).prodMk hv⟩,
      fun p => hg p.1 _ (v p.1 p.2).property⟩
  have h : r 1 = t 1 := by
    refine F.fourth_corner l r s t ?_ ?_ ?_ ?_ (l₀.trans s₀.symm) (l₁.trans t₀.symm)
      (s₁.trans ((hk j).symm.trans r₀.symm))
    · intro u
      change Moments.Satisfies (A 0) (v 0 u).val (l u)
      rw [h₀, hl]
      exact hL u
    · intro u
      change Moments.Satisfies (A 1) (v 1 u).val (r u)
      rw [h₁, hr]
      exact hR u
    · intro u
      change Moments.Satisfies (A u) (v u 0).val (s u)
      rw [(v u).source]
      exact hs u
    · intro u
      change Moments.Satisfies (A u) (v u 1).val (t u)
      rw [(v u).target]
      exact ht u
  have H : k i = N.permutes w b (k j) := Subtype.ext (N.F.separates _ _
    ((k i).property.trans (N.permutes w b (k j)).property.symm) ((hk i).trans (t₁.symm.trans (h.symm.trans r₁))))
  apply he.lift_injective φ.property.1
  refine H.trans ?_
  have hw := matches_profiniteAction w φ (profiniteAction w φ⁻¹ (eta _ b)) n M N he j
  have hφ : profiniteAction w φ (profiniteAction w φ⁻¹ (eta _ b)) = eta _ b := by
    rw [map_inv]
    exact (profiniteAction w φ).apply_symm_apply _
  rw [hφ, N.turn_eta] at hw
  exact hw.symm

end
end ZilberPink.Energy.Characters.Family
