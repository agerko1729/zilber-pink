import ZilberPink.TotalFamilyCenter
import ZilberPink.RealizedFamilyFlags

/-! An integral atlas over an open analytic family. Markings
come from continuation along the punctured fibers. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Filter Set Coordinates Matrix Infinitesimal BoundaryFamily PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
  {H : BoundaryFamily.Data E r} {s : E} {F U W : E × ℂ → Mat r} {z : ℂ} {Γ : Subgroup (RationalChange r)}

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {O : Set E}

structure Atlas (H : BoundaryFamily.Data E r) (F : E × ℂ → Mat r)
    (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (Γ : Subgroup (RationalChange r)) (O : Set E) : Prop where
  opened : IsOpen O
  connected : ∀ s ∈ O, PathConnectedSpace (H.D s)
  fiber : ∀ s ∈ O, Fiberwise H F a Γ s
  integral : ∀ e ∈ Γ, e.integral
  isometry : Γ ≤ PeriodSymmetry.isometries Q
  polar : ∀ s ∈ O, ∀ z, H.Polar w a Q F s z
  horizontal : ∀ s ∈ O, Horizontal H F a s

def space (H : BoundaryFamily.Data E r) (O : Set E) : Set (E × ℂ) := {p | p.1 ∈ O ∧ p.2 ∈ H.D p.1}

namespace Atlas

variable (D : Atlas H F w a Q Γ O) {i j k : space H O} {p : E × ℂ}

include D in
theorem isOpen_space : IsOpen (space H O) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨y,z⟩ ⟨hy,hz⟩
  exact ((continuous_fst.tendsto (y,z)).eventually (D.opened.eventually_mem hy)).and ((D.fiber y hy).regular.openAt z hz)

include D in
theorem exists_branch (i : space H O) : ∃ B, Branch H B i.val ∧ (i.val.2 = H.x → B i.val = H.L i.val.1) := by
  rcases i with ⟨⟨s,z⟩,hs,hz⟩
  have hr := (D.fiber s hs).regular
  by_cases he : z = H.x
  · subst z
    let x : H.D s := ⟨H.x,hr.mem⟩
    have hh : H.reaches s H.x (H.L s) := by
      let T := linearTable hr.fibers.self_of_nhds.1
      refine ⟨hr.mem,hr.mem,Path.refl x,fun _ => H.L s,fun _ => ?_,rfl,rfl⟩
      exact ⟨fun z => T.read x z (H.L s),T.solves x (H.L s) _ (T.mem x),.of_forall fun _ => (T.initial x (H.L s)).symm⟩
    obtain ⟨B,hB,h₀,h⟩ := hr.branch hh
    exact ⟨B,⟨hB,h⟩,fun _ => h₀⟩
  haveI := D.connected s hs
  obtain ⟨M,hM⟩ := hr.exists_reached hz
  obtain ⟨B,hB,_,h⟩ := hr.branch hM
  exact ⟨B,⟨hB,h⟩,fun h => (he h).elim⟩

def frame (i : space H O) : E × ℂ → Mat r := (D.exists_branch i).choose

def patch (i : space H O) := {p ∈ space H O | Branch H (D.frame i) p}

theorem initial (i : space H O) (h : i.val.2 = H.x) : D.frame i i.val = H.L i.val.1 :=
  (D.exists_branch i).choose_spec.2 h

theorem covers (i : space H O) : i.val ∈ D.patch i := ⟨i.property,(D.exists_branch i).choose_spec.1⟩

theorem isOpen_patch (i : space H O) : IsOpen (D.patch i) := by
  rw [isOpen_iff_mem_nhds]
  exact fun _ hp => (D.isOpen_space.eventually_mem hp.1).and hp.2.near

theorem det (hi : p ∈ D.patch i) : (D.frame i p).det ≠ 0 := hi.2.det (D.fiber p.1 hi.1.1).regular

def flags (i : space H O) := flat (D.frame i) F

theorem polarized (hi : p ∈ D.patch i) : D.flags i p ∈ polarizedFrames w a Q :=
  D.polar _ hi.1.1 _ _ hi.2.2.self_of_nhds

theorem analytic (hi : p ∈ D.patch i) : AnalyticAt ℂ (D.flags i) p :=
  analytic_flat hi.2 (D.fiber _ hi.1.1).regular ((D.fiber _ hi.1.1).analytic _ hi.1.2)

def comparison (i j : space H O) (p : E × ℂ) := (D.frame i p)⁻¹ * D.frame j p

theorem locally (hi : p ∈ D.patch i) (hj : p ∈ D.patch j) :
    ∃ e ∈ Γ, ∀ᶠ u in 𝓝 p, D.comparison i j u = e.l := by
  have ht : ReturnLevel H Γ p.1 := (D.opened.eventually_mem hi.1.1).mono fun y hy => (D.fiber y hy).returns
  obtain ⟨e,he,hh⟩ := hi.2.change hj.2 (D.fiber _ hi.1.1).regular ht
  refine ⟨e,he,?_⟩
  filter_upwards [hh,(D.isOpen_patch i).eventually_mem hi] with u he hu
  rw [comparison,he,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (D.det hu))]

def change (i j : space H O) (p : E × ℂ) := RealizedFamily.PositiveSystem.integers (D.comparison i j p)

theorem locallyConstant (hi : p ∈ D.patch i) (hj : p ∈ D.patch j) :
    ∀ᶠ u in 𝓝 p, D.change i j u = D.change i j p := by
  obtain ⟨e,_,he⟩ := D.locally hi hj
  exact he.mono fun _ hu => congrArg RealizedFamily.PositiveSystem.integers (hu.trans he.self_of_nhds.symm)

theorem cast_change (hi : p ∈ D.patch i) (hj : p ∈ D.patch j) :
    (D.change i j p).map (Int.castRingHom ℂ) = D.comparison i j p := by
  obtain ⟨e,he,hh⟩ := D.locally hi hj
  rw [change,hh.self_of_nhds]
  ext u v
  have ht := (D.integral e he).1 u v
  change ((RealizedFamily.PositiveSystem.integers e.l u v:ℤ):ℂ) = _
  rw [RealizedFamily.PositiveSystem.integers,dif_pos ht]
  exact ht.choose_spec

theorem self (hi : p ∈ D.patch i) : D.change i i p = 1 := by
  apply RealizedFamily.PositiveSystem.map_inj
  rw [D.cast_change hi hi,comparison,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (D.det hi))]
  simp

theorem cocycle (hi : p ∈ D.patch i) (hj : p ∈ D.patch j) (hk : p ∈ D.patch k) :
    D.change i j p * D.change j k p = D.change i k p := by
  apply RealizedFamily.PositiveSystem.map_inj
  rw [Matrix.map_mul,D.cast_change hi hj,D.cast_change hj hk,D.cast_change hi hk,
    comparison,comparison,comparison,mul_assoc,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (D.det hj))]

end Atlas
end
end ZilberPink.Fuchsian.TotalFamily
