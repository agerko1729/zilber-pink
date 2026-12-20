import ZilberPink.BoundaryPositivityReturns
import ZilberPink.FramedReturnsConjugacy
import ZilberPink.PeriodSymmetryGroup
import ZilberPink.RealDomainAction

/-! Fundamental matrices continued from a common interior frame. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Infinitesimal Coordinates
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {r : ℕ} {A : ℂ → Mat r} {D : Set ℂ} {Γ : Subgroup (RationalChange r)}
  {x y z : ℂ} {M N U : Mat r}

def Reach (D : Set ℂ) (A : ℂ → Mat r) (x : ℂ) (M : Mat r) (y : ℂ) (N : Mat r) : Prop :=
  ∃ (hx : x ∈ D) (hy : y ∈ D) (γ : Path (⟨x,hx⟩ : D) (⟨y,hy⟩ : D)) (f : I → Mat r),
    Along (LinearAt A) γ f ∧ f 0 = M ∧ f 1 = N

def Returns (D : Set ℂ) (A : ℂ → Mat r) (x : ℂ) (M : Mat r) (Γ : Subgroup (RationalChange r)) : Prop :=
  ∀ N, Reach D A x M x N → ∃ e ∈ Γ, N = M * e.l

theorem reach_move (ha : AnalyticOnNhd ℂ A D) {u v : D} (γ : Path u v) (M : Mat r) :
    Reach D A u.val M v.val ((linearTable ha).transport.move γ M) :=
  ⟨u.property,v.property,γ,(linearTable ha).transport.continuation γ M⟩

theorem move_mul (ha : AnalyticOnNhd ℂ A D) {u v : D} (γ : Path u v) (M N : Mat r) :
    (linearTable ha).transport.move γ (M*N) = (linearTable ha).transport.move γ M * N := by
  obtain ⟨f,hf,h₀,h₁⟩ := (linearTable ha).transport.continuation γ M
  have he : Along (LinearAt A) γ (fun s => f s * N) := by
    intro t
    obtain ⟨J,hJ,hU⟩ := hf t
    exact ⟨_,hJ.mono (fun _ hz => (hz.mul_const N).congr_deriv (mul_assoc _ _ _)),
      hU.mono fun _ h => congrArg (· * N) h⟩
  simpa only [h₀,h₁] using (linearTable ha).endpoint he

theorem Reach.trans (ha : AnalyticOnNhd ℂ A D) (h : Reach D A x M y N) (k : Reach D A y N z U) :
    Reach D A x M z U := by
  obtain ⟨hx,hy,γ,f,hf,rfl,rfl⟩ := h
  obtain ⟨_,hz,δ,g,hg,h₀,rfl⟩ := k
  have he := reach_move ha (γ.trans δ) (f 0)
  rwa [(linearTable ha).transport.compose,Equiv.trans_apply,(linearTable ha).endpoint hf,
    ← h₀,(linearTable ha).endpoint hg] at he

theorem Reach.det (ha : AnalyticOnNhd ℂ A D) (hd : M.det ≠ 0) (h : Reach D A x M y N) : N.det ≠ 0 := by
  obtain ⟨_,_,_,_,hf,h₀,rfl⟩ := h
  exact hf.linear_det ha (h₀.symm ▸ hd) 1

theorem Returns.change (h : Returns D A x M Γ) (ha : AnalyticOnNhd ℂ A D)
    (k : Reach D A x M y N) (l : Reach D A x M y U) : ∃ e ∈ Γ, U = N * e.l := by
  obtain ⟨hx,hy,γ,_⟩ := show Reach D A x M y N from k
  let B := (linearTable ha).transport.move γ.symm
  obtain ⟨e,he,he'⟩ := h _ (k.trans ha (reach_move ha γ.symm N))
  obtain ⟨f,hf,hf'⟩ := h _ (l.trans ha (reach_move ha γ.symm U))
  refine ⟨e⁻¹ * f,Γ.mul_mem (Γ.inv_mem he) hf,B.injective ?_⟩
  unfold B
  rw [move_mul,he',hf',RationalChange.mul_l,RationalChange.inv_l,mul_assoc,←mul_assoc e.l,e.lv,one_mul]

theorem Returns.recenter (h : Returns D A x M Γ) (ha : AnalyticOnNhd ℂ A D)
    (k : Reach D A x M y N) : Returns D A y N Γ :=
  fun _ l => h.change ha k (k.trans ha l)

theorem returns_of_generates (ha : AnalyticOnNhd ℂ A D) {v : D} {S : Set (Path v v)}
    (hs : Generates S) (hd : M.det ≠ 0) (h : ∀ γ ∈ S, ∃ e ∈ Γ, returnMatrix A γ M = e.l) :
    Returns D A v.val M Γ := by
  let C := linearTable ha
  have he (g : FundamentalGroup D v) : ∃ e ∈ Γ, C.loops v g M = M * e.l := by
    have ht : g ∈ Submonoid.closure ((fun γ => FundamentalGroup.fromPath (.mk γ)) '' S) := by rw [hs];trivial
    induction ht using Submonoid.closure_induction with
    | mem a ha' =>
      obtain ⟨γ,hγ,rfl⟩ := ha'
      obtain ⟨e,he,he'⟩ := h γ hγ
      exact ⟨e,he,by rw [C.loops_apply,←he',returnMatrix_eq_transport ha,
        mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]⟩
    | one => exact ⟨1,Γ.one_mem,by simp⟩
    | mul a b _ _ ia ib =>
      obtain ⟨e,he,he'⟩ := ia
      obtain ⟨f,hf,hf'⟩ := ib
      obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
      change FundamentalGroup.fromPath (.mk γ) = a at hγ
      subst a
      refine ⟨e*f,Γ.mul_mem he hf,?_⟩
      rw [map_mul,Equiv.Perm.mul_apply,hf',C.loops_apply,move_mul,←C.loops_apply,he',RationalChange.mul_l,mul_assoc]
  rintro _ ⟨_,_,γ,F,hF,h₀,rfl⟩
  obtain ⟨e,hE,he⟩ := he (.fromPath (.mk γ))
  exact ⟨e,hE,by rwa [C.loops_apply,←h₀,C.endpoint hF,h₀] at he⟩

end
end ZilberPink.Fuchsian.BoundaryFamily
