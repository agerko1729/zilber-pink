import ZilberPink.BoundaryFamilyRankLeaf
import ZilberPink.GenericGraphPoint

/-! Recenter the split presentation where no new relation over
the algebraic numbers holds in the ambient tuple. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Filter Set Coordinates BoundaryFamily Specialization ArithmeticKernel
open scoped Topology
noncomputable section

variable {n h l r : ℕ} {p : Vec h} {C : Chart p n} {P : Finset ℂ} {H : BoundaryFamily.Data (Vec n) r}
  {F : Vec n × ℂ → Mat r} {d : Fin r → ℤ}

def shift (u v : Vec n) := u+v

theorem shift_tends (u : Vec n) : Tendsto (shift u) (𝓝 0) (𝓝 u) := by
  have hh : Continuous (shift u) := continuous_const.add continuous_id
  simpa only [shift,add_zero] using hh.tendsto 0

theorem recenter_chart (C : Chart p n) :
    ∀ᶠ u in 𝓝 0, Specialization.Specializes (C.g u) p → ∃ D : Chart (C.g u) n, D.g = C.g ∘ shift u := by
  have hr : ∀ᶠ t in 𝓝 0, ∀ᶠ y in 𝓝 (C.g t), Specialization.Specializes p y → C.g (y ∘ C.idx - p ∘ C.idx) = y := by
    have h := eventually_eventually_nhds.mpr C.recover
    have h₀ : Tendsto C.g (𝓝 0) (𝓝 p) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
    exact h₀.eventually h
  filter_upwards [C.analytic.eventually_analyticAt,eventually_eventually_nhds.mpr C.coords,
    eventually_eventually_nhds.mpr C.lands,hr] with u ha hc hl hr h
  have he : shift u 0 = u := add_zero u
  refine ⟨⟨C.idx,C.g ∘ shift u,ha.comp_of_eq (analyticAt_const.fun_add analyticAt_id) he,
    congrArg C.g he,?_,?_,?_⟩,rfl⟩
  · filter_upwards [(shift_tends u).eventually hc] with t ht
    rw [Function.comp_apply,ht,hc.self_of_nhds,shift,add_assoc]
  · exact ((shift_tends u).eventually hl).mono fun _ ht f hf => ht f (h f hf)
  filter_upwards [hr] with y hy hp
  have he := hy (fun f hf => hp f (hl.self_of_nhds f hf))
  rw [Function.comp_apply,shift,hc.self_of_nhds,
    show u + (y ∘ C.idx - (p ∘ C.idx + u)) = y ∘ C.idx - p ∘ C.idx by abel,he]

theorem recenter_regular {g : Vec n → ℂ} (hg : RegularOverAlgebraics C.g g) :
    ∀ᶠ u in 𝓝 0, RegularOverAlgebraics (C.g ∘ shift u) (g ∘ shift u) := by
  obtain ⟨a,b,hh⟩ := hg
  exact (eventually_eventually_nhds.mpr hh).mono fun u hu => ⟨a,b,(shift_tends u).eventually hu⟩

theorem recenter_poly {g : Vec n → Polynomial ℂ} (hg : Poly C g) :
    ∀ᶠ u in 𝓝 0, ∀ D : Chart (C.g u) n, D.g = C.g ∘ shift u → Poly D (g ∘ shift u) := by
  obtain ⟨k,hk⟩ := hg.bound
  have hr := (eventually_all_finset (Finset.range (k+1))).mpr (fun i _ => recenter_regular (hg.coeff i))
  filter_upwards [hr] with u hu D he
  refine ⟨fun j => ?_,k,fun t => hk _⟩
  by_cases hj : j ≤ k
  · rw [he]
    exact hu j (Finset.mem_range.mpr (by omega))
  have hz (t) : ((g ∘ shift u) t).coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt ((hk _).trans_lt (by omega))
  simp_rw [hz]
  simpa only [Rat.cast_zero] using (regular_rat (C:=D) 0)

theorem recenter_frame {g : Vec n → PlaneFlag.PolMat r} (hg : PolyFrame C g) :
    ∀ᶠ u in 𝓝 0, ∀ D : Chart (C.g u) n, D.g = C.g ∘ shift u → PolyFrame D (g ∘ shift u) :=
  (eventually_all.mpr fun i => eventually_all.mpr fun j => recenter_poly (hg i j)).mono fun _ ht D h i j => ht i j D h

theorem recenter_profile (A : SplitProfile C H P F d l) :
    ∀ᶠ u in 𝓝 0, Specialization.Specializes (C.g u) p → ∃ D : Chart (C.g u) n,
      Nonempty (SplitProfile D (H.reparam (shift u)) (A.points u) (reparam (shift u) F) d l) := by
  filter_upwards [recenter_chart C,recenter_frame A.poly,recenter_frame A.flag,
    eventually_all.mpr fun i => recenter_regular (A.pos i),eventually_eventually_nhds.mpr A.fibers] with u hC hN hB hp hf hu
  obtain ⟨D,he⟩ := hC hu
  refine ⟨D,⟨⟨A.u ∘ shift u,fun i => ?_,?_,A.numerator ∘ shift u,A.filtered ∘ shift u,hN D he,hB D he,
    fun y z => A.value _ _,(shift_tends u).eventually hf⟩⟩⟩
  · rw [he]
    exact hp i
  simp only [Function.comp_apply,shift,add_zero,SplitProfile.points]

end
end ZilberPink.Fuchsian.TotalFamily
