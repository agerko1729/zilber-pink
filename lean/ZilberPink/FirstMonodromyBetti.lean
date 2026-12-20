import ZilberPink.FirstMonodromyReturn
import ZilberPink.PlaneConjugateRegular
import ZilberPink.PartialTransport
import ZilberPink.YPMonodromy

/-! For a realization of an integral variation on the punctured plane,
framed analytic monodromy reproduces the integral Betti representation. -/

namespace ZilberPink.Fuchsian.Realization

open Coordinates AffineLine PathCover Filter Infinitesimal Matrix
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {A : ℂ → Mat r}
    (C : Realization V A) {x y : punctured P}

def bettiAlong (γ : Path x y) (s : I) :=
  C.C (of (γ s).val (γ s).property) (γ s).val * (V.transportAlong (γ.map (classicalLine P).continuous) s).l

theorem bettiAlong_solves (γ : Path x y) : Along (LinearAt A) γ (C.bettiAlong γ) := by
  let δ := γ.map (classicalLine P).continuous
  let u := fun s => (model P).value (δ s)
  let L := V.transportAlong δ
  intro s
  refine ⟨fun z => C.C (u s) z * (L s).l,?_,?_⟩
  · filter_upwards [C.equation_near (u s)] with z hz
    exact (hz.2.mul_const _).congr_deriv (mul_assoc _ _ _)
  have he := ((model P).eventually_point_iff (u s) (fun w => ∀ h : (model P).value w ∈ V.patch (u s),
    C.C ((model P).value w) (coord ((model P).value w)) * (V.transition (V.covers _) h).l =
      C.C (u s) (coord ((model P).value w)))).mpr (C.overlap (u s))
  filter_upwards [V.transportAlong_near δ s,δ.continuous.continuousAt.eventually he] with t ht hk
  obtain ⟨h,h'⟩ := ht
  have hl : L t = V.transition (V.covers (u t)) h * L s := by
    change V.transition h (V.covers (u t)) * L t = L s at h'
    rw [← h',←mul_assoc,V.transition_mul,V.transition_self,one_mul]
  change C.C (u t) (coord (u t)) * (L t).l = C.C (u s) (coord (u t)) * (L s).l
  rw [hl,RationalChange.mul_l,←mul_assoc,hk h]

theorem returnMatrix_eq_betti (γ : Path x x) :
    returnMatrix A γ (C.C (of x.val x.property) x.val) =
      V.loopMatrices (classicalLine P) x (.fromPath (.mk γ)) := by
  have h₀ : C.bettiAlong γ 0 = C.C (of x.val x.property) x.val := by
    simp [bettiAlong,RationalChange.ofLattice,LinearMap.toMatrix'_id]
  rw [returnMatrix_eq (fun s => C.analytic_connection (γ s).property) (C.bettiAlong_solves γ) h₀,
    bettiAlong,V.transportAlong_one,V.loopMatrices_path]
  simp only [γ.target]
  exact nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (C.det (of x.val x.property)))

end
end ZilberPink.Fuchsian.Realization
