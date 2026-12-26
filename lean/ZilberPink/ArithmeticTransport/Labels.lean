import ZilberPink.CharacterChange
import ZilberPink.CharacterReduction
import ZilberPink.RiemannArithmeticMatches
import ZilberPink.RiemannArithmeticNatural
import ZilberPink.RiemannArithmeticProfinite
import ZilberPink.RiemannMomentConjugacy
import ZilberPink.RiemannMomentPresentation

/-!
# Connected covers and conjugation of labeled monodromy

A connected transitive action determines its conjugate up to the
prescribed labeling, even when the punctures move.
-/

namespace ZilberPink.RiemannCover
open Function Set PathCover
noncomputable section
variable {P Q : Finset ℂ} {n m : ℕ} {x : punctured P} {y : punctured Q}
  {σ : ℂ ≃+* ℂ} {ι : Type}

def Model.read (M : Model P n) (L : ι ≃ M.layer x) (g : Loops x) (i : ι) :=
  L.symm (M.permutes x g (L i))

theorem Model.read_eq (M : Model P n) (L : ι ≃ M.layer x) (g : Loops x) (i : ι) :
    L (M.read L g i) = M.permutes x g (L i) := L.apply_symm_apply _

namespace Model.Conjugate
variable {M : Model P n} {M' : Model Q n} (H : M.Conjugate σ M') (hz : σ x.val = y.val)

def layerEquiv : M.layer x ≃ M'.layer y where
  toFun i := ⟨H.map i.val, Subtype.ext (by rw [H.proj, i.property, hz])⟩
  invFun i := ⟨H.symm.map i.val, Subtype.ext (by rw [H.symm.proj, i.property,←hz, σ.symm_apply_apply])⟩
  left_inv i := Subtype.ext (H.symm_map _)
  right_inv i := Subtype.ext (H.map_symm _)

end Model.Conjugate

variable {M : Model P n} {T : Model P m} (L : ι ≃ M.layer x) (U : ι ≃ T.layer x)

theorem Arrow.read_eq (A : Arrow M T) (h : ∀ i, A.layer (L i) = U i) :
    M.read L = T.read U := by
  funext g i
  apply U.injective
  rw [←h, M.read_eq, T.read_eq,←h,←M.turn_eta,←T.turn_eta, A.natural]

theorem exists_labeled_arrow [PathConnectedSpace M.Ω] (i : ι) (h : M.read L = T.read U) :
    ∃ A : Arrow M T, ∀ j, A.layer (L j) = U j := by
  obtain ⟨A, hA⟩ := Arrow.exists_of_loop_le (L i) (U i) (by
    intro g hg
    rw [←T.read_eq,←h, Model.read, hg, L.symm_apply_apply])
  refine ⟨A, fun j => ?_⟩
  obtain ⟨g, hg⟩ := M.permutes_reaches x (PathConnectedSpace.joined (L i).val (L j).val)
  have ht : M.read L g i = j := L.injective ((M.read_eq L g i).trans hg)
  rw [←hg,←M.turn_eta, A.natural, hA, T.turn_eta,←T.read_eq,←h, ht]

/-- A connected labeled action determines the action on conjugate covers,
even when conjugation moves the punctures. -/
theorem conjugate_read [PathConnectedSpace M.Ω] (i : ι) {M' : Model Q n} {T' : Model Q m}
    (H : M.Conjugate σ M') (K : T.Conjugate σ T') (hz : σ x.val = y.val)
    (h : M.read L = T.read U) :
    M'.read (L.trans (H.layerEquiv hz)) = T'.read (U.trans (K.layerEquiv hz)) := by
  obtain ⟨A, hA⟩ := exists_labeled_arrow L U i h
  refine (A.conjugate H K).read_eq _ _ fun j => Subtype.ext ?_
  exact (A.conjugate_map H K _).trans (congrArg K.map (congrArg Subtype.val (hA j)))

end
end ZilberPink.RiemannCover

/-!
## Topological transport of a connected labeled cover
-/

namespace ZilberPink.RiemannCover
open Energy.Characters Function Set PathCover
noncomputable section
variable {X Y : Plane} {d n : ℕ} (M : Model X.P n) (L : Fin d ≃ M.layer X.w)

def RealizedAt (X : Plane) {d : ℕ} (f : X.G → Fin d → Fin d) : Prop :=
  ∃ (n : ℕ) (M : Model X.P n) (L : Fin d ≃ M.layer X.w), PathConnectedSpace M.Ω ∧ M.read L = f

theorem realizedAt_change (e : Change X Y) {f : X.G → Fin d → Fin d} (hf : RealizedAt X f) :
    RealizedAt Y (f ∘ e.loops.symm) := by
  obtain ⟨n, M, L, hM, rfl⟩ := hf
  let π := e.restrict ∘ M.π
  have he : π ⁻¹' {Y.w} = M.π ⁻¹' {X.w} := by
    ext v
    change e.restrict (M.π v) = Y.w ↔ M.π v = X.w
    rw [←e.restrict_center, e.restrict.injective.eq_iff]
  have hs : (π ⁻¹' {Y.w}).Finite := he.symm ▸ (M.S.size X.w).1
  obtain ⟨S⟩ := exists_sheets (M.S.cover.homeomorph_comp e.restrict) Y.w hs
  obtain ⟨m, F, _⟩ := S.exists_distinct_coordinates S.separators
  let T := Model.of F
  let U : Fin d ≃ T.layer Y.w := L.trans (Equiv.setCongr he.symm)
  refine ⟨m, T, U, hM, funext fun g => funext fun i => ?_⟩
  obtain ⟨h, rfl⟩ := e.loops.surjective g
  rw [comp_apply, MulEquiv.symm_apply_apply]
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective h.toPath
  change FundamentalGroup.fromPath (.mk γ) = h at hγ
  subst h
  rw [e.loops_apply]
  apply U.injective
  rw [T.read_eq]
  apply Subtype.ext
  change (T.permutes Y.w _ (U i)).val = (L (M.read L _ i)).val
  rw [M.read_eq]
  let a := M.S.cover.liftPath γ.toContinuousMap (L i).val (γ.source.trans (L i).property.symm)
  let δ := e.onPath γ
  have ha : a = S.cover.liftPath δ.toContinuousMap (U i).val (δ.source.trans (U i).property.symm) := by
    apply (S.cover.eq_liftPath_iff' _).mpr
    refine ⟨funext fun t => ?_, M.S.cover.liftPath_zero ..⟩
    exact congrArg e.restrict (congrFun (M.S.cover.liftPath_lifts ..) t)
  exact DFunLike.congr_fun ha.symm 1

end
end ZilberPink.RiemannCover

namespace ZilberPink.Energy.Characters.Family
open Function Set Filter RiemannCover
open scoped Topology
noncomputable section
variable {B : Type} [TopologicalSpace B] {q d : ℕ} (D : Family B q)
abbrev Markings (d : ℕ) := (D.sheets (Fin d → Fin d)).Total
def IsLabeling (u : D.Markings d) := RealizedAt (D.X u.proj) u.label

theorem isLabeling_local : IsLocallyConstant (D.IsLabeling (d := d)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  rintro ⟨x, f⟩
  filter_upwards [(D.sheets (Fin d → Fin d)).eventually_point ⟨x, f⟩] with u hu
  obtain ⟨y, g⟩ := u
  obtain ⟨h, he⟩ := hu
  let e := (D.chart x).e y h
  have hg : g = f ∘ e.loops.symm := eq_of_heq (Sheets.Total.mk.inj he).2
  change RealizedAt (D.X y) g = RealizedAt (D.X x) f
  rw [hg]
  apply propext
  refine ⟨fun hv => ?_, realizedAt_change e⟩
  have hc := realizedAt_change e.symm hv
  rw [Change.loops_symm] at hc
  have he : (f ∘ e.loops.symm) ∘ (e.loops.symm).symm = f :=
    funext fun i => congrArg f (e.loops.symm_apply_apply i)
  rwa [he] at hc

theorem IsLabeling.joined {u v : D.Markings d} (h : D.IsLabeling u) (h' : Joined u v) : D.IsLabeling v := by
  obtain ⟨γ⟩ := h'
  have ht : IsLocallyConstant (fun t => D.IsLabeling (γ t)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun t =>
      γ.continuous.continuousAt.eventually ((IsLocallyConstant.iff_eventually_eq _).mp D.isLabeling_local (γ t))
  have hh := ht.apply_eq_of_preconnectedSpace 0 1
  rw [γ.source, γ.target] at hh
  exact hh.mp h

end
end ZilberPink.Energy.Characters.Family

/-!
## Labeled moment equations on a pointed punctured plane
-/

namespace ZilberPink.RiemannCover.Moments
open Function Set PathCover Coordinates
open Energy.Characters (Plane)
noncomputable section
variable {X Y : Plane} {d n m : ℕ}

structure Marked (X : Plane) (d n m : ℕ) where
  a : Base d n m X.P
  row : Fin d → Vec n
  inj : Injective row
  sat : ∀ i, Satisfies a.val X.w.val (row i)

namespace Marked
variable (u : Marked X d n m)

def model : Model X.P n :=
  Model.of (coordinates u.a (sheets u.a) (Homeomorph.refl _) (fun _ => rfl))

theorem coords : range u.model.F.pos = locus u.a := range_pos u.a (sheets u.a) (Homeomorph.refl _) (fun _ => rfl)

def tag (i : Fin d) : u.model.layer X.w := ⟨⟨(X.w, u.row i), u.sat i⟩, rfl⟩

theorem tag_bijective : Bijective u.tag :=
  (Nat.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => u.inj (congrArg (fun y : u.model.layer X.w => u.model.F.v y.val) h),
      (Nat.card_fin _).trans (u.model.S.size X.w).2.symm⟩

def label : Fin d ≃ u.model.layer X.w := Equiv.ofBijective _ u.tag_bijective
def read := u.model.read u.label

theorem label_eq (i : Fin d) : u.model.F.v (u.label i).val = u.row i := rfl

variable (v : Marked Y d n m) {σ : ℂ ≃+* ℂ} (hp : ∀ t, t ∈ X.P ↔ σ t ∈ Y.P)
    (hz : σ X.w.val = Y.w.val)
    (ha : v.a.val = σ ∘ u.a.val) (hr : ∀ i, v.row i = σ ∘ u.row i)

include ha hp in
theorem conjugate : u.model.Conjugate σ v.model := by
  unfold Model.Conjugate
  rw [u.coords, v.coords, transform_locus u.a σ hp, show transform u.a σ hp = v.a from Subtype.ext ha.symm]

include hr in
theorem label_conjugate (h : u.model.Conjugate σ v.model) :
    u.label.trans (h.layerEquiv hz) = v.label := by
  refine Equiv.ext fun i => Subtype.ext (v.model.F.separates _ _ ?_ ?_)
  · exact (h.layerEquiv hz (u.label i)).property.trans (v.label i).property.symm
  · exact (congrArg Fin.tail (h.pos (u.label i).val)).trans (hr i).symm

end Marked
end
end ZilberPink.RiemannCover.Moments

/-!
## A transitive permutation action determines its conjugate
-/

namespace ZilberPink.RiemannCover
open Function Set PathCover
open Energy.Characters (Plane)
noncomputable section
variable {d : ℕ} {X Y : Plane} {σ : ℂ ≃+* ℂ}

def Relabels (σ : ℂ ≃+* ℂ) (X Y : Plane) (f : X.G → Fin d → Fin d)
    (g : Y.G → Fin d → Fin d) : Prop :=
  ∃ (hz : σ X.w.val = Y.w.val) (n : ℕ) (M : Model X.P n) (N : Model Y.P n)
    (H : M.Conjugate σ N) (L : Fin d ≃ M.layer X.w),
    M.read L = f ∧ N.read (L.trans (H.layerEquiv hz)) = g

variable {f : X.G → Fin d → Fin d}

theorem RealizedAt.unique_relabels (hf : RealizedAt X f)
    (hp : ∀ t, t ∈ X.P ↔ σ t ∈ Y.P) (hz : σ X.w.val = Y.w.val) :
    ∃! g, Relabels σ X Y f g := by
  obtain ⟨n, M, L, hm, he⟩ := hf
  obtain ⟨k, m, a, e, h⟩ := Moments.exists_presentation M.S
  obtain ⟨N, hN⟩ := Moments.conjugate a M.S e h σ hp
  let A := Model.of (Moments.coordinates a M.S e h)
  let L' : Fin d ≃ A.layer X.w := L
  have he' : A.read L' = f := he
  haveI : PathConnectedSpace A.Ω := hm
  refine ⟨_,⟨hz, k, A, N, hN, L', he', rfl⟩, ?_⟩
  rintro _ ⟨_, _, T, T', hh, U, ht, rfl⟩
  by_cases hd : Nonempty (Fin d)
  · exact (conjugate_read L' U (Classical.choice hd) hN hh hz (he'.trans ht.symm)).symm
  exact funext fun _ => funext fun i => (hd ⟨i⟩).elim

theorem Relabels.fixed {s : baseAut X.w} {g : X.G → Fin d → Fin d}
    (h : Relabels s.val X X f g) :
    ∃ (n : ℕ) (M : Model X.P n) (L : Fin d ≃ M.layer X.w),
      M.read L = f ∧ ∀ u i, L (g u i) = M.turn X.w (profiniteAction X.w s⁻¹ (Trace.eta _ u)) (L i) := by
  obtain ⟨hz, n, M, N, hN, L, hf, rfl⟩ := h
  refine ⟨n, M, L, hf, fun u i => (hN.layerEquiv hz).injective ?_⟩
  have ht := matches_profiniteAction X.w s (profiniteAction X.w s⁻¹ (Trace.eta _ u)) n M N hN (L i)
  have he : profiniteAction X.w s (profiniteAction X.w s⁻¹ (Trace.eta _ u)) = Trace.eta _ u := by
    rw [map_inv]
    exact (profiniteAction X.w s).apply_symm_apply _
  rw [he, N.turn_eta] at ht
  exact (N.read_eq (L.trans (hN.layerEquiv hz)) u i).trans ht.symm

end
end ZilberPink.RiemannCover
