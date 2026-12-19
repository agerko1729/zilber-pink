import ZilberPink.ResolutionWeights
import ZilberPink.ResolutionScale

/-!
# Reducing the vertical order by monomial substitutions
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section

open Weierstrass
variable {d m : ℕ} {b : Vec d → ℂ} {F : Ultrafilter (Pair d)}

def Vertical (d m : ℕ) : Prop :=
  ∀ (z : ℂ) (F : Ultrafilter (Pair d)), (F : Filter (Pair d)) ≤ 𝓝 (0,z) →
    ∀ (f : Pair d → ℂ), AnalyticAt ℂ f (0,z) →
      analyticOrderAt (fun t => f (0,t+z)) 0 < m →
      ∀ (b : Vec d → ℂ), AnalyticAt ℂ b 0 → (∃ᶠ y in 𝓝 0, b y ≠ 0) →
        Solved (d+1) F (0,z) (fun x => b x.1 * f x)

theorem Vertical.scale (h : Vertical d (m+1)) (hF : (F : Filter (Pair d)) ≤ 𝓝 (0,0))
    {a : Ex d} {g c : Vec d → Vec (m+1)} (hb : Normal b) (hg : AnalyticAt ℂ g 0)
    (hg₀ : g 0 ≠ 0) (hg' : g 0 (Fin.last m) = 0)
    (he : ∀ᶠ x in 𝓝 0, ∀ i : Fin (m+1), c x i = mon a x ^ (m+1-i.val) * g x i) :
    Solved (d+1) F (0,0) (prepared b c) := by
  rcases stretch_cases a F hF with ⟨z,hz,h'⟩|hi
  swap
  · exact prepared_inverse hb hg he hi
  obtain ⟨G,hG,heq⟩ := lift_ultra h'
  let B := fun x => b x * mon a x ^ (m+1)
  have hB : Normal B := hb.mul ((show Normal (mon a) from ⟨a,form_mon a⟩).pow (m+1))
  let f := fun x : Pair d => monic (g x.1) x.2
  have hf : AnalyticAt ℂ f (0,z) := analytic_monic (hg.comp_of_eq analyticAt_fst rfl) analyticAt_snd
  have hs := h z G hG f hf (small_order _ hg₀ hg' z) B hB.choose_spec.analytic hB.nonzero
  apply Solved.comp (analytic_stretch a (0,z)) hz heq.ge
  apply hs.congr
  filter_upwards [(continuous_fst.tendsto ((0,z) : Pair d)).eventually he] with t ht
  change (b t.1 * mon a t.1 ^ (m+1)) * monic (g t.1) t.2 = b t.1 * monic (c t.1) (mon a t.1 * t.2)
  rw [monic_scale _ _ ht,mul_assoc]

def baseChange (u : Vec d → Vec d) (x : Pair d) : Pair d := (u x.1,x.2)

theorem lift_base {z : ℂ} (hF : (F : Filter (Pair d)) ≤ 𝓝 (0,z)) (C : Chart d (F.map Prod.fst) 0) :
    ∃ G : Ultrafilter (Pair d), (G : Filter (Pair d)) ≤ 𝓝 (0,z) ∧
      map (baseChange C.g) (G : Filter (Pair d)) = F := by
  apply lift_ultra
  exact le_map_prod C.lifts ((continuous_snd.tendsto (0,z)).mono_left hF)

theorem Resolves.vertical_power (hd : Resolves d) (hF : (F : Filter (Pair d)) ≤ 𝓝 (0,0))
    (hb : AnalyticAt ℂ b 0) (hb' : ∃ᶠ x in 𝓝 0, b x ≠ 0) (k : ℕ) :
    Solved (d+1) F (0,0) (fun x => b x.1 * x.2 ^ k) := by
  obtain ⟨C,hC⟩ := hd (F.map Prod.fst) ((continuous_fst.tendsto (0,0)).mono_left hF) b hb hb'
  obtain ⟨G,hG,heq⟩ := lift_base hF C
  apply Solved.comp (g := baseChange C.g) (y := (0,0)) (x := (0,0)) ((C.analytic.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd)
    (Prod.ext C.center rfl) heq.ge
  let A := productChart hG
  have hs : Normal (fun t => (A.g t).2) :=
    (Normal.coordinate 0).congr (.of_forall fun t => (add_zero (t 0)).symm)
  have hf : Normal (fun t => b (C.g (A.g t).1)) :=
    hC.pull (analyticAt_fst.comp A.analytic) (congrArg Prod.fst A.center) fun i => Normal.coordinate i.succ
  exact ⟨A,hf.mul (hs.pow k)⟩

theorem Vertical.depressed (h : Vertical d (m+1)) (hd : Resolves d)
    (hF : (F : Filter (Pair d)) ≤ 𝓝 (0,0)) (hb : AnalyticAt ℂ b 0) (hb' : ∃ᶠ x in 𝓝 0, b x ≠ 0)
    {c : Vec d → Vec (m+1)} (hc : AnalyticAt ℂ c 0) (hc' : ∀ x, c x (Fin.last m) = 0) :
    Solved (d+1) F (0,0) (prepared b c) := by
  by_cases hn : ∃ i, ∃ᶠ x in 𝓝 0, c x i ≠ 0
  swap
  · push Not at hn
    apply (hd.vertical_power hF hb hb' (m+1)).congr
    filter_upwards [(continuous_fst.tendsto ((0,0) : Pair d)).eventually (eventually_all.mpr hn)] with x hx
    rw [prepared,show c x.1 = 0 from funext hx,monic_zero]
  have ht : (F.map Prod.fst : Filter (Vec d)) ≤ 𝓝 0 := (continuous_fst.tendsto (0,0)).mono_left hF
  obtain ⟨C,a,g,hC,hg,⟨i,hi⟩,hg',he⟩ := hd.weights ht (fun i : Fin (m+1) => m+1-i.val)
    (fun i => Nat.sub_pos_of_lt i.isLt) (fun i x => c x i) (analyticAt_pi_iff.mp hc) hn hb hb'
  obtain ⟨G,hG,heq⟩ := lift_base hF C
  have ha : AnalyticAt ℂ (baseChange C.g) (0,0) := (C.analytic.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
  refine Solved.comp ha (Prod.ext C.center rfl) heq.ge ?_
  let v : Vec d → Vec (m+1) := fun x j => g j x
  have hv : v 0 ≠ 0 := fun h => hi (congrFun h i)
  have hv' : v 0 (Fin.last m) = 0 := congrFun (hg' _ (Eventually.of_forall hc')) 0
  exact h.scale (c := c ∘ C.g) hG hC (analyticAt_pi_iff.mpr hg) hv hv' (eventually_all.mpr he)

end
end ZilberPink.ComplexGerms.Resolution
