import ZilberPink.TotalFamilyDense

/-! Full transversality on an analytic parameterization with a
split arithmetic profile and no high fixed endomorphism at its center. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Filter Set Coordinates BoundaryFamily Specialization PathCover HiggsGerm PlaneVariation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {n h l r k : ℕ} {p : Vec h} {C : Chart p n} {P : Finset ℂ} {H : BoundaryFamily.Data (Vec n) r}
  {F : Vec n × ℂ → Mat r} {d a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {f : Vec k → Vec n} {s : Vec k} {Γ : Subgroup (RationalChange r)}

theorem horizontal_center (D : SplitProfile C H P F d l) (hf : AnalyticAt ℂ f s) (h₀ : f s = 0)
    (h : Actual (H.reparam f) (reparam f F) w a Q P s)
    (he : Test (H.reparam f) (reparam f F) a s)
    (hh : ∀ᶠ y in 𝓝 s, Fiberwise (H.reparam f) (reparam f F) a Γ y) :
    Horizontal (H.reparam f) (reparam f F) a s := by
  obtain ⟨V,x,R,_,rfl,_,hc⟩ := h.center
  let U := D.motion.reparam hf h₀
  apply horizontal_of_arithmetic (C:=C) hc hh ((test_iff hc).mp he).endVanishing U hf h₀
  intro p
  cases p with
  | none => exact D.infinite_end hf h₀ V.label
  | some i => exact D.finite_end hf h₀ V.label i

theorem horizontal_recenter {u : Vec n} {q : Vec h} {D : Chart q n}
    (A : SplitProfile D (H.reparam (shift u)) P (reparam (shift u) F) d l)
    (hf : AnalyticAt ℂ f s) (hu : f s = u)
    (h : Actual (H.reparam f) (reparam f F) w a Q P s)
    (he : Test (H.reparam f) (reparam f F) a s)
    (hh : ∀ᶠ y in 𝓝 s, Fiberwise (H.reparam f) (reparam f F) a Γ y) :
    Horizontal (H.reparam f) (reparam f F) a s := by
  let g := fun t => f t - u
  have hg : AnalyticAt ℂ g s := hf.fun_sub analyticAt_const
  have h₀ : g s = 0 := by simp [g,hu]
  have hr : shift u ∘ g = f := by funext t;simp [g,shift]
  have hd : (H.reparam (shift u)).reparam g = H.reparam f :=
    (show (H.reparam (shift u)).reparam g = H.reparam (shift u ∘ g) from rfl).trans (congrArg _ hr)
  have hb : reparam g (reparam (shift u) F) = reparam f F :=
    (show reparam g (reparam (shift u) F) = reparam (shift u ∘ g) F from rfl).trans (congrArg (fun f => reparam f F) hr)
  rw [←hd,←hb] at h he hh ⊢
  exact horizontal_center A hg h₀ h he hh

theorem horizontal_leaf (D : SplitProfile C H P F d l) (hf : AnalyticAt ℂ f s) (h₀ : f s = 0)
    (he : Test (H.reparam f) (reparam f F) a s)
    (hh : ∀ᶠ y in 𝓝 s, Fiberwise (H.reparam f) (reparam f F) a Γ y)
    (hp : ∀ᶠ y in 𝓝 s, Actual (H.reparam f) (reparam f F) w a Q (D.points (f y)) y) :
    ∀ᶠ y in 𝓝 s, Horizontal (H.reparam f) (reparam f F) a y := by
  have hk := hh.self_of_nhds
  have hm := he.near hk.regular (hk.analytic _ hk.regular.mem) (hk.det _ hk.regular.mem)
  have ht : Tendsto f (𝓝 s) (𝓝 0) := h₀ ▸ hf.continuousAt.tendsto
  apply dense_horizontal (C.analytic.comp_of_eq hf h₀) hh
  filter_upwards [ht.eventually (recenter_profile D),hm,eventually_eventually_nhds.mpr hh,
    hf.eventually_analyticAt,hp] with y hy htest hh hf hp hg
  have hg' : Specialization.Specializes (C.g (f y)) p := by simpa only [Function.comp_apply,h₀,C.center] using hg
  obtain ⟨D,⟨A⟩⟩ := hy hg'
  exact horizontal_recenter A hf rfl hp htest hh

end
end ZilberPink.Fuchsian.TotalFamily
