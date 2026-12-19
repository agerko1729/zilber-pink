import ZilberPink.ComparableEndsClasses

/-!
# Uniform finiteness and logarithmic bounds for comparable heights

The bounds are uniform on a transverse neighborhood and for all real
parts in the indicated strip. They can depend on the fixed ratio bound.
-/

namespace ZilberPink.Coordinates.JointCusp.Pencils

open Filter Set Matrix WeightDescent NormedSpace
open scoped Topology

variable {k d r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {N : Fin k → Mat r}
    (h : JointCusp.Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hF : JointCusp.Unwinds a H N F)

include h hn hF

theorem finite_comparable (hw : w = 2*p) {A : ℝ} (hA : 0 ≤ A) (R K : ℝ) :
    ∃ (B ε C : ℝ) (S : Finset (Vec r)), 0 < ε ∧ ∀ (t : ℝ), B ≤ t → ∀ (z : Vec k) (y : Vec d),
      (z,y) ∈ sector k d A t → ‖y‖ < ε → ‖z+star z‖ ≤ R → ∀ v, Integral v →
        v ∈ step a (H (z,y)) p → (pairing Q v v).re ≤ K →
        v ∈ S ∧ ∃ c : Vec k, ‖c‖ ≤ C ∧ (generator N (z-c)).mulVec v = 0 := by
  classical
  by_contra hf
  let S (n : ℕ) := (MetricCompact.finite_integral_norm_le (I := Fin r) n).toFinset
  have hh (n : ℕ) : ∃ (t : ℝ) (z : Vec k) (y : Vec d) (v : Vec r),
      (n:ℝ) ≤ t ∧ (z,y) ∈ sector k d A t ∧ ‖y‖ < 1/((n:ℝ)+1) ∧ ‖z+star z‖ ≤ R ∧
      Integral v ∧ v ∈ step a (H (z,y)) p ∧ (pairing Q v v).re ≤ K ∧
      ¬ (v ∈ S n ∧ ∃ c : Vec k, ‖c‖ ≤ n ∧ (generator N (z-c)).mulVec v = 0) := by
    by_contra hg
    refine hf ⟨n,1/((n:ℝ)+1),n,S n,by positivity,?_⟩
    intro t ht z y hz hy hr v hv hp hK
    exact Classical.byContradiction fun hb => hg ⟨t,z,y,v,ht,hz,hy,hr,hv,hp,hK,hb⟩
  choose t z y v ht hz hy hr hv hp hK hb using hh
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have hL : (L:Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have ht' : Tendsto (fun n : ℕ => (n:ℝ)) (L:Filter ℕ) atTop := tendsto_natCast_atTop_atTop.mono_left hL
  have hy' : Tendsto y (L:Filter ℕ) (𝓝 0) := squeeze_zero_norm' (Eventually.of_forall fun i => (hy i).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hL)
  have hS : Approach (L:Filter ℕ) z y t A R :=
    ⟨hA,tendsto_atTop_mono ht ht',hy',Eventually.of_forall hz,Eventually.of_forall hr⟩
  obtain ⟨u,s,c,hu,hc,_,he⟩ := h.classes_stable hn hF hw hS (Eventually.of_forall hv) (Eventually.of_forall hp) (Eventually.of_forall hK)
  obtain ⟨i,⟨he,ha⟩,hi,hc⟩ := (he.and ((ht'.eventually (eventually_ge_atTop (max ‖u‖ (‖s‖+1)))).and
    (hc.norm.eventually (gt_mem_nhds (lt_add_one _))))).exists
  apply hb i
  rw [he]
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hi
  exact ⟨(Set.Finite.mem_toFinset _).mpr ⟨hu,h₁⟩,c i,hc.le.trans h₂,ha⟩

end ZilberPink.Coordinates.JointCusp.Pencils
