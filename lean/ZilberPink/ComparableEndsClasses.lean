import ZilberPink.ComparableEndsStable
import ZilberPink.ComparableEndsPencilTests

/-! # Bounded Hodge classes in a sector of comparable logarithmic heights -/

namespace ZilberPink.Coordinates.JointCusp.Pencils

open Filter Matrix WeightEstimate WeightDescent NormedSpace
open scoped Topology

variable {α : Type} {l : Ultrafilter α} {k d r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {N : Fin k → Mat r}
    (h : JointCusp.Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hF : JointCusp.Unwinds a H N F)
    {v : α → Vec r} {z : α → Vec k} {y : α → Vec d} {t : α → ℝ} {A R K : ℝ}

include h hn hF

theorem classes_stable (hw : w = 2*p) (hS : Approach (l:Filter α) z y t A R)
    (hi : ∀ᶠ i in (l:Filter α), Integral (v i))
    (hs : ∀ᶠ i in (l:Filter α), v i ∈ step a (H (z i,y i)) p)
    (hq : ∀ᶠ i in (l:Filter α), (pairing Q (v i) (v i)).re ≤ K) :
    ∃ (u : Vec r) (s : Vec k) (c : α → Vec k), Integral u ∧ Tendsto c (l:Filter α) (𝓝 s) ∧
      (action N (-s)).mulVec u ∈ step a (F 0) p ∧
      ∀ᶠ i in (l:Filter α), v i = u ∧ (generator N (z i-c i)).mulVec u = 0 := by
  let m : Fin k → ℕ := 1
  have hm : ∀ i, 0 < m i := fun _ => zero_lt_one
  obtain ⟨D⟩ := exists_chains (hn.rational_ray m) (nilpotent_generator hn.commute hn.nilp _)
  obtain ⟨C,n,hv⟩ := h.class_estimates hn hm D hS hw hi hs hq
  have hf := h.limiting_tests hn hF hm D hS (hv.mono fun _ hh => hh.2.2) hs
  obtain ⟨b,hb⟩ := limit_of_bounded hS.strip
  have he : Tendsto (fun i => -z i + star (-z i)) (l:Filter α) (𝓝 (-b)) := by
    simpa only [star_neg,neg_add] using hb.neg
  obtain ⟨u,s,c,hu,_,hc,hs,he⟩ := (h.grading hn hF hm D).stabilizes hw hi
    (hv.mono fun _ hh => hh.1) (hv.mono fun _ hh => hh.2.1) he hf
  refine ⟨u,-s,fun i => -c i,hu,hc.neg,by rwa [neg_neg],?_⟩
  filter_upwards [he] with i he
  refine ⟨he.1,?_⟩
  have hh : direction N u (-z i-c i) = 0 := he.2
  change direction N u (z i - -c i) = 0
  rw [show z i - -c i = -(-z i-c i) by abel,map_neg,hh,neg_zero]

end ZilberPink.Coordinates.JointCusp.Pencils
