import ZilberPink.RealCMImaginary

/-!
# Infinite sets of CM tuples force a real direction at infinity

Normalize by the largest absolute value after choosing a conjugate
principal at a slot of maximal discriminant. The other slots have
uniformly sublinear imaginary part in this same normalization.
-/

namespace ZilberPink.Legendre.RealCM

open Set Filter Coordinates
open scoped Topology
noncomputable section
variable {k : ℕ}

def conjugates (A : Set (Vec k)) : Set (Vec k) := {v | ∃ u ∈ A, ∃ σ : ℂ ≃+* ℂ, σ ∘ u = v}

def HasRealDirection (A : Set (Vec k)) : Prop :=
  ∃ v : Vec k, ‖v‖ = 1 ∧ (∀ i, (v i).im = 0) ∧
    ((0:ℝ),v) ∈ closure {u : ℝ × Vec k | ∃ y ∈ A, 0 < u.1 ∧ u.2 = u.1 • y}

def simultaneous (A : Set (Vec k)) : Set (Vec k) :=
  {u | (∀ i, u i ∈ exceptional) ∧ jInvariant ∘ u ∈ A}

theorem large_real_conjugates {A : Set (Vec k)} (h : (simultaneous A).Infinite) :
    ∃ C : ℝ, ∀ t : ℝ, ∃ v ∈ conjugates A, t < ‖v‖ ∧ ∀ i, (v i).im^2 ≤ C + 2*‖v‖ := by
  obtain ⟨C,_,hb⟩ := imaginary_bound
  refine ⟨C,fun t => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.and (Delta.principal_large 768 t 0))
  have hn : ∃ u ∈ simultaneous A, ∃ i, N ≤ discIndex (u i) := by
    by_contra! hm
    exact h ((Set.Finite.pi' (fun _ : Fin k => finite_discIndex N)).subset fun u hu i => ⟨hu.1 i,(hm u hu i).le⟩)
  obtain ⟨u,hu,i,hi⟩ := hn
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (fun l => discIndex (u l)) ⟨i,Finset.mem_univ _⟩
  let m := discIndex (u j)
  obtain ⟨h₁,h₂⟩ := hN m (hi.trans (hj i (Finset.mem_univ _)))
  obtain ⟨σ,hσ⟩ := conjugate_dominant (hu.1 j)
  let v := σ ∘ (jInvariant ∘ u)
  have hv (i) : v i = jInvariant (σ (u i)) := map_jInvariant σ _
  have hr : ‖Andre.j (CM.principal m)‖ ≤ ‖v‖ := by
    have hh := norm_le_pi_norm v j
    rwa [hv,hσ] at hh
  refine ⟨v,⟨_,hu.2,σ,rfl⟩,lt_of_lt_of_le (by simpa only [pow_zero,mul_one,Andre.j] using h₂) hr,fun i => ?_⟩
  rw [hv]
  have hi := h₁ (σ (u i)) (exceptional_stable (hu.1 i) σ)
    ((discIndex_stable (hu.1 i) σ).le.trans (hj _ (Finset.mem_univ _)))
  linarith only [hi,hr]

theorem direction_of_infinite {A : Set (Vec k)} (h : (simultaneous A).Infinite) :
    HasRealDirection (conjugates A) := by
  obtain ⟨C,hC⟩ := large_real_conjugates h
  choose y hy ht hh using fun n : ℕ => hC (n:ℝ)
  let d := fun n => ‖y n‖⁻¹
  let x := fun n => d n • y n
  have hp (n) : 0 < ‖y n‖ := (Nat.cast_nonneg _).trans_lt (ht n)
  have hd (n) : 0 < d n := inv_pos.mpr (hp n)
  have he (n) : d n * ‖y n‖ = 1 := inv_mul_cancel₀ (hp n).ne'
  have hx (n) : ‖x n‖ = 1 := by rw [show x n = d n • y n from rfl,norm_smul,Real.norm_of_nonneg (hd n).le,he]
  have hl : Tendsto d atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n => (ht n).le) tendsto_natCast_atTop_atTop)
  obtain ⟨v,_,a,ha,hv⟩ := (isCompact_closedBall (0 : Vec k) 1).tendsto_subseq (x:=x) (fun n => by simp [hx])
  have hl' := hl.comp ha.tendsto_atTop
  refine ⟨v,?_,?_,mem_closure_of_tendsto (hl'.prodMk_nhds hv) (.of_forall fun n => ⟨y (a n),hy _,hd _,rfl⟩)⟩
  · exact tendsto_nhds_unique hv.norm (tendsto_const_nhds.congr' (.of_forall fun n => (hx _).symm))
  intro i
  have hi (n) : (x n i).im^2 ≤ (d n)^2*C + 2*d n := by
    have h' := mul_le_mul_of_nonneg_left (hh n i) (sq_nonneg (d n))
    rw [show x n i = d n • (y n i) from rfl,Complex.smul_im,smul_eq_mul,mul_pow]
    refine h'.trans_eq ?_
    linear_combination 2 * d n * he n
  have hlow := ((Complex.continuous_im.tendsto _).comp (tendsto_pi_nhds.mp hv i)).pow 2
  have hhigh := ((hl'.pow 2).mul_const C).add (hl'.const_mul 2)
  have hz := le_of_tendsto_of_tendsto hlow hhigh (.of_forall fun n => hi (a n))
  nlinarith only [hz]

theorem finite_of_no_real_direction {A : Set (Vec k)} (h : ¬ HasRealDirection (conjugates A)) :
    (simultaneous A).Finite := by
  by_contra hn
  exact h (direction_of_infinite hn)

theorem finite_singular_of_no_real_direction {A : Set (Vec k)} (h : ¬ HasRealDirection (conjugates A)) :
    {x ∈ A | ∀ i, x i ∈ Andre.singular}.Finite := by
  refine ((finite_of_no_real_direction h).image (fun u => jInvariant ∘ u)).subset ?_
  rintro v ⟨hv,he⟩
  rw [Andre.singular_eq] at he
  choose u hu h' using he
  have ht : jInvariant ∘ u = v := funext h'
  exact ⟨u,⟨hu,ht.symm ▸ hv⟩,ht⟩

end
end ZilberPink.Legendre.RealCM
