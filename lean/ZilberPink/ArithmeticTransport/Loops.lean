import ZilberPink.ArithmeticTransport.Conjugation
import ZilberPink.FamilyComparison.Comparison
import ZilberPink.MeridianOrbitAction

/-!
# Comparing action images on completed fibers

Finite observations on the completed group detect the geometric closure.
The same path transport compares arbitrary function orbits.
-/

/-!
## Transport of the whole loop group

The identity label on the target lifts to an isomorphism on the source.
Composing with an observation transports that observation along the same path
-/

namespace ZilberPink.Energy.Characters.Family
open Set Function Filter RiemannCover Trace
open scoped Topology
open private realized realized_local from ZilberPink.MeridianOrbitAction
noncomputable section
variable {B A : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q)

structure LoopTransport (y z : B) where
  loops : (D.X y).G ≃* (D.X z).G
  joined_id : Joined (⟨y, loops⟩ : (D.sheets (D.X z).G).Total) ⟨z, id⟩

variable {y z : B}

theorem transport_of_joined {f : (D.X y).G → A} {g : (D.X z).G → A}
    (h : Joined (⟨y, f⟩ : (D.sheets A).Total) ⟨z, g⟩) :
    ∃ T : D.LoopTransport y z, g ∘ T.loops = f := by
  obtain ⟨a,⟨γ⟩, he⟩ := D.lift_observations g id h.symm
  have ht : IsLocallyConstant (fun t => realized D z (γ t)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun t =>
      γ.continuous.continuousAt.eventually (realized_local D z (γ t))
  have hh := ht.apply_eq_of_preconnectedSpace 0 1
  rw [γ.source, γ.target] at hh
  have h₀ : realized D z ⟨z, id⟩ :=
    ⟨Change.refl _, MeridianOrbit.slide_refl _, by rw [Change.loops_refl];rfl⟩
  have h₁ : ∃ e : Change (D.X y) (D.X z), MeridianOrbit.Slide e ∧ a = e.loops := hh.mp h₀
  obtain ⟨e, _, ha⟩ := h₁
  subst a
  exact ⟨⟨e.loops,⟨γ.symm⟩⟩, he⟩

theorem exists_transport (h : Joined y z) : Nonempty (D.LoopTransport y z) := by
  let f (x : B) : (D.sheets Unit).Total := ⟨x, fun _ => ()⟩
  have hc : Continuous f := continuous_def.mpr fun S hS => isOpen_iff_mem_nhds.mpr fun x hx => by
    filter_upwards [hS (f x) hx,(D.chart x).opened.eventually_mem (D.chart x).mem] with y hy k
    exact hy k
  obtain ⟨T, _⟩ := D.transport_of_joined (show Joined (f y) (f z) from ⟨h.some.map hc⟩)
  exact ⟨T⟩

namespace LoopTransport
variable {D} (T : D.LoopTransport y z)

theorem joined (g : (D.X z).G → A) :
    Joined (⟨y, g ∘ T.loops⟩ : (D.sheets A).Total) ⟨z, g⟩ :=
  ⟨T.joined_id.some.map (D.continuous_mapRaw g)⟩

def symm : D.LoopTransport z y where
  loops := T.loops.symm
  joined_id := by
    have h := (T.joined T.loops.symm).symm
    rwa [show T.loops.symm ∘ T.loops = id from funext T.loops.symm_apply_apply] at h

def completed : Completed (D.X y).w ≃* Completed (D.X z).w where
  toFun := completedMap T.loops.toMonoidHom
  invFun := completedMap T.loops.symm.toMonoidHom
  left_inv := completed_ext ((completedMap_continuous _).comp (completedMap_continuous _))
    continuous_id (fun _ => by simp)
  right_inv := completed_ext ((completedMap_continuous _).comp (completedMap_continuous _))
    continuous_id (fun _ => by simp)
  map_mul' := map_mul (completedMap T.loops.toMonoidHom)

theorem continuous : Continuous T.completed := completedMap_continuous _

@[simp] theorem completed_symm : T.symm.completed = T.completed.symm := rfl

@[simp] theorem completed_eta (g : (D.X y).G) :
    T.completed (eta _ g) = eta _ (T.loops g) := completedMap_eta _ _

theorem joined_completed (g : Completed (D.X z).w → A) :
    Joined (⟨y, g ∘ T.completed ∘ eta _⟩ : (D.sheets A).Total) ⟨z, g ∘ eta _⟩ := by
  rw [show g ∘ T.completed ∘ eta _ = (g ∘ eta _) ∘ T.loops from
    funext fun t => congrArg g (T.completed_eta t)]
  exact T.joined _

end LoopTransport

theorem CarriesLabels.symm {s : baseAut (D.X y).w} {σ : baseAut (D.X z).w}
    (h : D.CarriesLabels y z s σ) : D.CarriesLabels z y σ s := by
  intro d f g hf hj
  obtain ⟨a, b, ha, hb, ht⟩ := h d g f (IsLabeling.joined D (u := ⟨z, f⟩) (v := ⟨y, g⟩) hf hj) hj.symm
  exact ⟨b, a, hb, ha, ht.symm⟩

end
end ZilberPink.Energy.Characters.Family

/-!
## Comparing field actions modulo geometric transport

The error in transporting one field action to the other fiber is geometric
in the pointwise closure. Membership is tested on the quotient projections,
without assuming the quotient kernels are preserved by either action
-/

namespace ZilberPink.Energy.Characters.Family
open Function Set Filter RiemannCover Trace Arithmetic
open scoped Topology
noncomputable section
variable {B : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q) (z : B)
local notation "w" => Plane.w (D.X z)

/-- Testing with arbitrary finite observations includes the projections
to the finite quotients of the completed group. -/
theorem geometric_of_observations (f : Completed w → Completed w) (hf : Continuous f)
    (h : ∀ (A : Type) [Finite A] [TopologicalSpace A] [DiscreteTopology A]
      (g : Completed w → A), Continuous g →
        Joined (⟨z, g ∘ eta _⟩ : (D.sheets A).Total) ⟨z, g ∘ f ∘ eta _⟩) :
    f ∈ closure (D.geometricActions z) := by
  apply closure_of_quotients _ hf
  intro N
  let d := ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of (D.X z).G)
  let k := ((ProfiniteGrp.limitCone d).π.app N).hom
  letI : Finite (d.obj N) := inferInstanceAs (Finite ((D.X z).G ⧸ N.toSubgroup))
  have ht : k ∘ f ∘ eta _ ∈ traceOrbit (D.action z) (k ∘ eta _) := by
    rw [← D.reached_action]
    exact h _ k k.continuous_toFun
  obtain ⟨t, ht⟩ := ht
  refine ⟨_, mem_range_self t, completedMap_continuous _, fun a => ?_⟩
  change _ = (completedMap (D.action z t).toMonoidHom (eta _ a)).val N
  rw [completedMap_eta]
  exact (congrFun ht a).symm

/-- Only automorphisms in the closure need have field representatives. -/
def ContainsGeometric (S : Subgroup (baseAut w)) : Prop :=
  ∀ a : MulAut (Completed w), ⇑a ∈ closure (D.geometricActions z) → a ∈ S.map (profiniteAction w)

def fieldOrbit {A : Type} (S : Subgroup (baseAut w)) (χ : Completed w → A) :=
  traceOrbit (fun s : S => profiniteAction w s.val) χ

namespace LoopTransport
variable {D z} {y : B} (T : D.LoopTransport y z)
local notation "v" => Plane.w (D.X y)
local notation "α" => profiniteAction v
local notation "β" => profiniteAction w
local notation "C" => MulAut.congr T.completed

theorem modulo {s : baseAut v} {σ : baseAut w} (h : D.CarriesLabels y z s σ) :
    ⇑(β σ * (C (α s))⁻¹) ∈ closure (D.geometricActions z) := by
  rw [← map_inv,← map_inv]
  let F := β σ ∘ T.completed ∘ α s⁻¹ ∘ T.completed.symm
  have hF : Continuous F := (continuous_profiniteAction _ _).comp
    (T.continuous.comp ((continuous_profiniteAction _ _).comp T.symm.continuous))
  change F ∈ closure (D.geometricActions z)
  apply D.geometric_of_observations z F hF
  intro A _ _ _ g hg
  let b := g ∘ β σ
  have hb : Continuous b := hg.comp (continuous_profiniteAction _ _)
  have hj := h.joined (hb.comp T.continuous) hb (T.joined_completed b)
  have he : b ∘ β σ⁻¹ ∘ eta _ = g ∘ eta _ := by
    rw [map_inv]
    exact funext fun t => congrArg g ((β σ).apply_symm_apply _)
  rw [he] at hj
  exact hj.symm.trans (T.symm.joined_completed (b ∘ T.completed ∘ α s⁻¹)).symm

variable (S : Subgroup (baseAut (D.X y).w)) (K : Subgroup (baseAut (D.X z).w))

def Compares : Prop := (S.map α).map (C).toMonoidHom = K.map β

theorem action_le (hK : D.ContainsGeometric z K)
    (hy : ∀ s ∈ S, ∃ σ ∈ K, D.CarriesLabels y z s σ) :
    (S.map α).map (C).toMonoidHom ≤ K.map β := by
  rintro _ ⟨_,⟨s, hs, rfl⟩, rfl⟩
  obtain ⟨σ, hσ, hc⟩ := hy s hs
  have he := hK _ (T.modulo hc)
  have hm : β σ ∈ K.map β := ⟨σ, hσ, rfl⟩
  change C (α s) ∈ K.map β
  simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] using
    (K.map β).mul_mem ((K.map β).inv_mem he) hm

/-- Only the target action must contain the geometric closure. -/
theorem decomposition (hK : D.ContainsGeometric z K)
    (hy : ∀ s ∈ S, ∃ σ ∈ K, D.CarriesLabels y z s σ)
    (hz : ∀ σ ∈ K, ∃ s ∈ S, D.CarriesLabels y z s σ) (a : MulAut (Completed w)) :
    a ∈ K.map β ↔ ∃ s ∈ S, ⇑(a * (C (α s))⁻¹) ∈ closure (D.geometricActions z) := by
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨s, hs, h⟩ := hz σ hσ
    exact ⟨s, hs, T.modulo h⟩
  rintro ⟨s, hs, h⟩
  have he : C (α s) ∈ K.map β := T.action_le S K hK hy ⟨_,⟨s, hs, rfl⟩, rfl⟩
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using (K.map β).mul_mem (hK _ h) he

theorem compares (hS : D.ContainsGeometric y S) (hK : D.ContainsGeometric z K)
    (hy : ∀ s ∈ S, ∃ σ ∈ K, D.CarriesLabels y z s σ)
    (hz : ∀ σ ∈ K, ∃ s ∈ S, D.CarriesLabels y z s σ) : T.Compares S K := by
  refine le_antisymm (T.action_le S K hK hy) ?_
  have he := T.symm.action_le K S hS fun σ hσ => by
    obtain ⟨s, hs, h⟩ := hz σ hσ
    exact ⟨s, hs, CarriesLabels.symm D h⟩
  intro a ha
  exact ⟨(C).symm a, he ⟨a, ha, rfl⟩,(C).apply_symm_apply a⟩

variable {T S K} {A : Type}

/-- This is an equality of entire orbits. No continuity or finiteness
of the function being transported is needed. -/
theorem Compares.orbit (h : T.Compares S K) (χ : Completed w → A) :
    (fun f => f ∘ T.completed) '' D.fieldOrbit z K χ = D.fieldOrbit y S (χ ∘ T.completed) := by
  have eq (g : MulAut (Completed v)) : (χ ∘ C g) ∘ T.completed = (χ ∘ T.completed) ∘ g := by
    funext t
    change χ (T.completed (g (T.completed.symm (T.completed t)))) = χ (T.completed (g t))
    rw [MulEquiv.symm_apply_apply]
  unfold Compares at h
  apply Subset.antisymm
  · rintro _ ⟨_,⟨σ, rfl⟩, rfl⟩
    have hm : β σ.val ∈ K.map β := ⟨σ.val, σ.property, rfl⟩
    rw [← h] at hm
    obtain ⟨_,⟨s, hs, rfl⟩, he⟩ := hm
    refine ⟨⟨s, hs⟩, ?_⟩
    change (χ ∘ T.completed) ∘ α s = (χ ∘ β σ.val) ∘ T.completed
    rw [←he]
    exact (eq _).symm
  rintro _ ⟨s, rfl⟩
  have hm : C (α s.val) ∈ K.map β := by
    rw [←h]
    exact ⟨_,⟨s.val, s.property, rfl⟩, rfl⟩
  obtain ⟨σ, hσ, he⟩ := hm
  refine ⟨χ ∘ β σ,⟨⟨σ, hσ⟩, rfl⟩, ?_⟩
  rw [he]
  exact eq _

theorem Compares.finite_iff (h : T.Compares S K) (χ : Completed w → A) :
    (D.fieldOrbit z K χ).Finite ↔ (D.fieldOrbit y S (χ ∘ T.completed)).Finite := by
  rw [← h.orbit χ]
  refine ⟨fun a => a.image _, fun a => a.of_finite_image ?_⟩
  intro f _ g _ he
  funext t
  obtain ⟨a, rfl⟩ := T.completed.surjective t
  exact congrFun he a

end LoopTransport
end
end ZilberPink.Energy.Characters.Family
