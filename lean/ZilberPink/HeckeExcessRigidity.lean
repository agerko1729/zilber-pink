import ZilberPink.HeckeExcessMotion
import ZilberPink.SheetDescent

/-!
# A matched pair persists on the regular seed locus
-/

namespace ZilberPink.Legendre.HeckeExcess

open Function Set Filter Coordinates DisjointCusp PlaneGraph TriangleCusp
open scoped Topology
noncomputable section
variable {d k : ℕ} [NeZero k] {p : PrimeChart.Pol k} {G : Family k} {u : Vec d → Seed k}

theorem not_free (hG : Together G) (hR : Ratios G)
    (ha : ∀ i, AnalyticAt ℂ (fun t => u t i) 0) (h₀ : u 0 = state G 0)
    (hg : ∀ᶠ t in 𝓝 0, ∃ H : Family k, state H 0 = u t ∧ Together H ∧ ∃ p ≠ 0, Vanishes p H) :
    ∀ᶠ t in 𝓝 0, ¬ Free (Seed.y (u t)) := by
  let P (i : Fin k) := Patch.pick ((G i).y 0)
  have hgood : Seed.Good (u 0) := h₀.symm ▸ Seed.good_state G
  have hv (i) : Seed.y (u 0) i ∈ (P i).region := by rw [h₀,Seed.y_state]; exact mem_pick (G i).hy
  have hP : ∀ᶠ t in 𝓝 0, ∀ i, Seed.y (u t) i ∈ (P i).region :=
    eventually_all.mpr fun i => (ha (i,.inl 1)).continuousAt.eventually ((P i).isOpen.mem_nhds (hv i))
  let J := {ij : Fin k × Fin k // ij.1 ≠ ij.2}
  let T (j : J) (t : Vec d) := ratio P (u t) j.val.1 j.val.2
  have hh := motion_entries P ha hgood hv
  have hT (j : J) : Entries (T j) := (hh _).1.mul ((hh _).1.inv (hh _).2)
  have hd (j : J) : (T j 0).det ≠ 0 := by
    simp only [T,ratio,Matrix.det_mul]
    exact mul_ne_zero (hh _).2 (inv_det (hh _).2)
  have hr : ∀ᶠ t in 𝓝 0, ∃ j, RealMap (T j t) := by
    filter_upwards [hg,hP] with t ht hm
    obtain ⟨H,he,hH,p,hp,hv⟩ := ht
    rw [←he] at hm
    obtain ⟨i,j,hij,h⟩ := real_pair P (H 0).hx (fun i => hH i 0) hm hp hv
    exact ⟨⟨(i,j),hij⟩,by simpa only [T,←he,ratio_state P hH] using h⟩
  obtain ⟨⟨⟨i,j⟩,hij⟩,he⟩ := fixed_of_real_cover hT
    (eventually_all.mpr fun j => (hT j).det.continuousAt.eventually_ne (hd j)) hr
  obtain ⟨a,ha⟩ := hR i
  obtain ⟨b,hb⟩ := hR j
  have hq : ratio P (u 0) i j = (b*a⁻¹).l := by
    rw [h₀,ratio_state P hG]
    simp only [P,operator_pick,ha,hb,RationalChange.mul_l,RationalChange.inv_l,Matrix.inv_eq_right_inv a.lv]
  filter_upwards [hg,hP,he] with t ht hm he hf
  obtain ⟨H,hs,hH,_⟩ := ht
  obtain ⟨c,hc,he⟩ := he
  change ratio P (u t) i j = c • ratio P (u 0) i j at he
  rw [←hs,hq] at he
  rw [←hs] at hm hf
  exact hf.2 i j hij (match_of_ratio hH hm hc he)

def Admissible (S : Set (Family k)) : Prop :=
  (∀ G ∈ S, Together G ∧ Ratios G) ∧ ∀ b ∈ closure (Seed.put '' S), Seed.Good (Seed.read b) →
    ∃ H, state H 0 = Seed.read b ∧ Together H ∧ ∃ p ≠ 0, Vanishes p H

omit [NeZero k] in
theorem admissible_graphs (hp : p ≠ 0) : Admissible (graphs p) := by
  refine ⟨fun _ h => ⟨h.1,h.2.2⟩,fun _ h hg => ?_⟩
  obtain ⟨G,he,ht,hv⟩ := Seed.recover_closure h hg
  exact ⟨G,he,ht,p,hp,hv⟩

theorem local_rank {S : Set (Family k)} (hS : Admissible S) {Z : Subvariety (Seed.base k).X}
    (hz : (Z : Set (Seed.base k).X) ⊆ closure (Seed.put '' S)) (hG : G ∈ S)
    (hx : Seed.put G ∈ (Z : Set (Seed.base k).X))
    (L : (Seed.base k).M.LocalPlot Z (Seed.put G) d) :
    (joint k).V.data.a ((Seed.out_regular k).imageClosure Z) < k := by
  let u := Seed.read ∘ L.g
  have h₀ : u 0 = state G 0 := by simp only [u,comp_apply,L.center,Seed.read_put]
  have ha (i) : AnalyticAt ℂ (fun t => u t i) 0 := analyticAt_pi_iff.mp
    (L.plot.analytic_chart (AffinePrincipal.nonzero _ (L.g 0))) ((Seed.e k i).succ)
  have hg : ∀ᶠ t in 𝓝 0, ∃ H, state H 0 = u t ∧ Together H ∧ ∃ p ≠ 0, Vanishes p H := by
    filter_upwards [good_near ha (h₀.symm ▸ Seed.good_state G),L.lands] with t ht hl
    exact hS.2 _ (hz hl) ht
  have hn := L.near_on_of_eventually hx (P:=fun v => ¬ Free (Seed.y (Seed.read v))) (not_free (hS.1 G hG).1 (hS.1 G hG).2 ha h₀ hg)
  let W := (joint k).V.pullback (Seed.out_regular k)
  obtain ⟨z,hz,hf,_,he⟩ := W.exists_maxima_near (Seed.base k).smooth hx hn
  have he' : (joint k).V.pointOrbitRank (Seed.out z) = (joint k).V.data.a ((Seed.out_regular k).imageClosure Z) :=
    he.trans ((joint k).V.pullback_ranks (Seed.out_regular k) (power k).smooth Z).2
  rw [rank_ordinary,Seed.out_read] at he'
  have hl := Factors.parameterClasses_le (Seed.y (Seed.read z))
  have hne := mt HeckeSurface.free_of_rank (hf hz)
  rw [Nat.card_fin] at hl hne
  omega

end
end ZilberPink.Legendre.HeckeExcess
