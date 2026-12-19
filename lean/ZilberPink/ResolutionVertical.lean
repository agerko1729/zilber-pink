import ZilberPink.ResolutionLower

/-!
# Induction on the vertical order
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section

open Weierstrass
variable {d m : ℕ} {b : Vec d → ℂ} {F : Ultrafilter (Pair d)}

def translate (w : Vec d → ℂ) (x : Pair d) : Pair d := (x.1,x.2 + w x.1)

theorem translate_analytic {w : Vec d → ℂ} (hw : AnalyticAt ℂ w 0) (z : ℂ) :
    AnalyticAt ℂ (translate w) (0,z) :=
  analyticAt_fst.prod (analyticAt_snd.fun_add (hw.comp_of_eq analyticAt_fst rfl))

theorem translate_lift {w : Vec d → ℂ} (hw : AnalyticAt ℂ w 0) {z : ℂ} (hz : w 0 = z)
    (hF : (F : Filter (Pair d)) ≤ 𝓝 (0,z)) :
    ∃ G : Ultrafilter (Pair d), (G : Filter (Pair d)) ≤ 𝓝 (0,0) ∧
      map (translate w) (G : Filter (Pair d)) = F := by
  have ha := (translate_analytic hw.fun_neg z).continuousAt.tendsto.mono_left hF
  have he : translate (fun t => - w t) (0,z) = (0,0) := by simp [translate,hz]
  rw [he] at ha
  exact lift_ultra (le_map_of_section ha (Eventually.of_forall fun t => by simp [translate]))

theorem Vertical.prepared (h : Vertical d m) (hd : Resolves d) (hF : (F : Filter (Pair d)) ≤ 𝓝 (0,0))
    (hb : AnalyticAt ℂ b 0) (hb' : ∃ᶠ x in 𝓝 0, b x ≠ 0) {c : Vec d → Vec m}
    (hc : AnalyticAt ℂ c 0) (hc' : c 0 = 0) :
    Solved (d+1) F (0,0) (Resolution.prepared b c) := by
  cases m with
  | zero =>
    apply (hd.vertical_power hF hb hb' 0).congr
    exact .of_forall fun _ => by simp [Resolution.prepared,monic,lower]
  | succ m =>
    let w := fun x => -c x (Fin.last m) / (m+1 : ℕ)
    have hn : ((m+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hw : AnalyticAt ℂ w 0 := ((analyticAt_pi_iff.mp hc _).fun_neg).fun_div analyticAt_const hn
    have hz : w 0 = 0 := by simp [w,hc']
    obtain ⟨G,hG,heq⟩ := translate_lift hw hz hF
    have hu : translate w (0,0) = (0,0) := by simp [translate,hz]
    apply Solved.comp (translate_analytic hw 0) hu heq.ge
    have he (x) : shift (c x) (w x) (Fin.last m) = 0 := by
      rw [shift_last,show w x = -c x (Fin.last m) / (m+1 : ℕ) from rfl,mul_div_cancel₀ _ hn,add_neg_cancel]
    apply (h.depressed hd hG hb hb' (analytic_shift hc hw) he).congr
    exact .of_forall fun t => congrArg (b t.1 * ·) (monic_shift ..)

theorem Vertical.succ (h : Vertical d m) (hd : Resolves d) : Vertical d (m+1) := by
  intro z F hF f hf ho b hb hb'
  by_cases hh : analyticOrderAt (fun t => f (0,t+z)) 0 < m
  · exact h z F hF f hf hh b hb hb'
  have he : analyticOrderAt (fun t => f (0,t+z)) 0 = m := by
    obtain ⟨l,hl⟩ := ENat.ne_top_iff_exists.mp (ho.trans_le le_top).ne
    rw [← hl] at hh ho ⊢
    norm_cast at hh ho ⊢
    omega
  let w := fun _ : Vec d => z
  have hw : AnalyticAt ℂ w 0 := analyticAt_const
  obtain ⟨G,hG,heq⟩ := translate_lift hw rfl hF
  have hz : translate w (0,0) = (0,z) := by simp [translate,w]
  have ha := translate_analytic hw 0
  apply Solved.comp ha hz heq.ge
  obtain ⟨c,u,hc,hc',hu,hu',he⟩ := Weierstrass.preparation (hf.comp_of_eq ha hz) he
  apply ((h.prepared hd hG hb hb' hc hc').mul_unit hu hu').congr
  filter_upwards [he] with t ht
  change (b t.1 * monic (c t.1) t.2) * u t = b t.1 * (f ∘ translate w) t
  rw [ht,mul_assoc]

theorem Resolves.vertical (h : Resolves d) (m : ℕ) : Vertical d m := by
  induction m with
  | zero => exact fun _ _ _ _ _ ho => (not_lt_zero ho).elim
  | succ _ ih => exact ih.succ h

end
end ZilberPink.ComplexGerms.Resolution
