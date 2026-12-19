import ZilberPink.AnalyticScalarImage

/-!
# Finite vertical sections of a hypersurface

Each vertical root persists under horizontal perturbations. A Baire
argument then gives one parameter near which all the roots stay
away from the excluded divisor, even without a bound on their number.
-/

namespace ZilberPink.Coordinates.Radial

open Filter Set Weierstrass
open scoped Topology

variable {d : ℕ} {S : Set (Vec d × ℂ)} {D : Vec d × ℂ → ℂ}

def OneEquation (S : Set (Vec d × ℂ)) (u : Vec d × ℂ) : Prop :=
  ∃ f : Vec d × ℂ → ℂ, AnalyticAt ℂ f u ∧ ∀ᶠ v in 𝓝 u, v ∈ S ↔ f v = 0

theorem OneEquation.zeros {u : Vec d × ℂ} (h : OneEquation S u) :
    ComplexGerms.ZerosAt S u := by
  obtain ⟨f,hf,he⟩ := h
  exact (ComplexGerms.ZerosAt.zero hf).congr (he.mono fun _ h => h.symm)

theorem OneEquation.prepared {x : Vec d} {w : ℂ} (h : OneEquation S (x,w))
    (hs : (x,w) ∈ S) (hf : {z | (x,z) ∈ S}.Finite) :
    ∃ (m : ℕ) (c : Vec d → Vec m), m ≠ 0 ∧ AnalyticAt ℂ c x ∧ c x = 0 ∧
      ∀ᶠ u in 𝓝 (x,w), u ∈ S ↔ monic (c u.1) (u.2 - w) = 0 := by
  obtain ⟨f,ha,he⟩ := h
  have ht : Tendsto (fun z : ℂ => (x,w+z)) (𝓝 0) (𝓝 (x,w)) := by
    simpa using (show Continuous (fun z : ℂ => (x,w+z)) by fun_prop).tendsto 0
  have hn : analyticOrderAt (fun z : ℂ => f (x,w+z)) 0 ≠ ⊤ := by
    intro htop
    have h' : ∀ᶠ z in 𝓝 (0 : ℂ), (x,w+z) ∈ S := by
      filter_upwards [ht.eventually he,analyticOrderAt_eq_top.mp htop] with z hz hz'
      exact hz.mpr hz'
    have H : ((fun z : ℂ => w+z) ⁻¹' {z | (x,z) ∈ S}).Finite :=
      hf.preimage (fun _ _ _ _ h => add_left_cancel h)
    exact (mem_closure_iff_frequently.mp (H.countable.dense_compl ℂ 0))
      (h'.mono fun _ hz h => h hz)
  obtain ⟨m,c,hc,h₀,hh⟩ := prepare_at ha hn
  have h' := (he.and hh).mono fun _ h => h.1.trans h.2
  refine ⟨m,c,?_,hc,h₀,h'⟩
  have hzero := h'.self_of_nhds.mp hs
  rintro rfl
  simp [monic,lower] at hzero

theorem OneEquation.persists {x : Vec d} {w : ℂ} (h : OneEquation S (x,w))
    (hs : (x,w) ∈ S) (hf : {z | (x,z) ∈ S}.Finite) {P : Vec d × ℂ → Prop}
    (hp : ∀ᶠ u in 𝓝 (x,w), P u) :
    ∀ᶠ y in 𝓝 x, ∃ z, (y,z) ∈ S ∧ P (y,z) := by
  obtain ⟨m,c,hm,hc,h₀,he⟩ := h.prepared hs hf
  have ht : Tendsto (fun u : Vec d × ℂ => (u.1,w+u.2)) (𝓝 (x,0)) (𝓝 (x,w)) := by
    simpa using (show Continuous (fun u : Vec d × ℂ => (u.1,w+u.2)) by fun_prop).tendsto (x,0)
  filter_upwards [eventually_all_roots hc h₀ (ht.eventually (he.and hp))] with y hy
  have hdeg : (monicPoly (c y)).natDegree ≠ 0 := (monicPoly_degree _).2.trans_ne hm
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (monicPoly (c y)) (Polynomial.degree_ne_of_natDegree_ne hdeg)
  have hz' : monic (c y) z = 0 := by simpa only [Polynomial.IsRoot.def,eval_monicPoly] using hz
  obtain ⟨h₁,h₂⟩ := hy z hz'
  exact ⟨w+z,h₁.mpr (by simpa using hz'),h₂⟩

structure Family (S : Set (Vec d × ℂ)) (D : Vec d × ℂ → ℂ) : Prop where
  analytic : ∀ u, AnalyticAt ℂ D u
  avoids : ∀ u ∈ S, D u ≠ 0
  equation : ∀ u, D u ≠ 0 → OneEquation S u
  finite : ∀ x, {w | (x,w) ∈ S}.Finite
  bound : ∃ C : ℝ, 0 < C ∧ ∀ u ∈ S, ‖u.2‖ ≤ C * (1 + ‖u.1‖)

namespace Family

variable (h : Family S D)
include h

theorem mem_of_closure {u : Vec d × ℂ} (hc : u ∈ closure S) (hd : D u ≠ 0) : u ∈ S := by
  obtain ⟨f,hf,he⟩ := h.equation u hd
  apply he.self_of_nhds.mpr
  by_contra hn
  exact (mem_closure_iff_frequently.mp hc)
    ((he.and (hf.continuousAt.eventually_ne hn)).mono fun _ hv hs => hv.2 (hv.1.mp hs))

theorem exists_away : ∃ (a : Vec d) (ε : ℝ), 0 < ε ∧
    ∀ᶠ x in 𝓝 a, ∀ w, (x,w) ∈ S → ε ≤ ‖D (x,w)‖ := by
  classical
  let A := fun n : ℕ => {x : Vec d | ∀ w, (x,w) ∈ S → 1 ≤ (n : ℝ) * ‖D (x,w)‖}
  have hc (n) : IsClosed (A n) := by
    apply isOpen_compl_iff.mp
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    change ¬ ∀ w, (x,w) ∈ S → 1 ≤ (n : ℝ) * ‖D (x,w)‖ at hx
    push Not at hx
    obtain ⟨w,hw,hlt⟩ := hx
    have he : ∀ᶠ u in 𝓝 (x,w), (n : ℝ) * ‖D u‖ < 1 :=
      (continuousAt_const.mul (h.analytic _).continuousAt.norm).eventually_lt continuousAt_const hlt
    filter_upwards [(h.equation _ (h.avoids _ hw)).persists hw (h.finite x) he] with y hy
    obtain ⟨z,hz,hz'⟩ := hy
    exact fun hh => hz'.not_ge (hh z hz)
  have hu : ⋃ n, A n = univ := by
    apply eq_univ_of_forall
    intro x
    have hw : ∀ᶠ n : ℕ in atTop, ∀ w ∈ (h.finite x).toFinset, 1 ≤ (n : ℝ) * ‖D (x,w)‖ := by
      apply (eventually_all_finset _).mpr
      intro w hw
      have hd : 0 < ‖D (x,w)‖ := norm_pos_iff.mpr (h.avoids _ ((h.finite x).mem_toFinset.mp hw))
      obtain ⟨k,hk⟩ := exists_nat_gt (1 / ‖D (x,w)‖)
      filter_upwards [eventually_ge_atTop k] with n hn
      exact (div_le_iff₀ hd).mp (hk.le.trans (Nat.cast_le.mpr hn))
    obtain ⟨n,hn⟩ := hw.exists
    exact mem_iUnion.mpr ⟨n,fun w hw => hn w ((h.finite x).mem_toFinset.mpr hw)⟩
  obtain ⟨n,a,ha⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  refine ⟨a,1 / ((n : ℝ)+1),by positivity,?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp ha] with x hx w hw
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
  nlinarith [hx w hw,norm_nonneg (D (x,w))]

end Family
end ZilberPink.Coordinates.Radial
