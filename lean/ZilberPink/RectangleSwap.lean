import ZilberPink.RectangleLimit

/-!
# ADC swap inequality from relative laws and the midpoint inequality
-/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section


open Transport

variable {X I : Type*} [PseudoMetricSpace X] {l : Filter I} [l.NeBot]
  (L : X → X → I → Law) (U : X → X) (b e p : X)

/-- The limit pseudometric may identify distinct labels. Only the comparison
    between the two reference states and the baseline motion need small tails. -/
theorem swap_of_laws (h : HasMidpoints X) (hi : Isometry U)
    (hd : ∀ x y, Tendsto (fun i => (L x y i).second) l (𝓝 (dist x y ^ 2)))
    (ht : SmallTails l (L b (U e))) (htb : SmallTails l (L b (U b)))
    (hb : Tendsto (fun i => (L b (U b) i).firstAbove 0) l (𝓝 0))
    (hp : Tendsto (fun i => (L p (U p) i).firstAbove 0) l (𝓝 0))
    (htri : ∀ᶠ i in l,
      Law.Through (L p (U e) i) (L (U p) (U e) i) (L p (U p) i) ∧
      Law.Through (L p b i) (L (U p) b i) (L p (U p) i) ∧
      Law.Through (L p (U e) i) (L p b i) (L b (U e) i) ∧
      Law.Through (L (U p) (U e) i) (L (U p) b i) (L b (U e) i))
    (hbpe : dist b p ^ 2 = dist b e ^ 2 + dist p e ^ 2)
    (heu : 2 * dist b e ^ 2 ≤ dist e (U e) ^ 2) :
    dist b (U e) = dist b e ∧ dist p (U e) = dist p e ∧ dist b e ≤ dist p e ∧
      (dist b e = dist p e → dist e (U e) ^ 2 = 2 * dist b e ^ 2) := by
  have hh := tendsto_nhds_unique (hd b (U b)) (Law.second_vanish htb hb)
  have hz : dist b (U b) = 0 := by nlinarith only [hh]
  have hfix (x : X) : dist b (U x) = dist b x := by
    have h₁ := dist_triangle b (U b) (U x)
    have h₂ := dist_triangle (U b) b (U x)
    rw [dist_comm (U b) b,hz,hi.dist_eq] at h₂
    rw [hz,hi.dist_eq] at h₁
    linarith only [h₁,h₂]
  have he := Law.anchored_eq ht hp htri (hd p (U e)) (hd p b) (hd (U p) (U e)) (hd (U p) b)
  rw [hi.dist_eq,dist_comm (U p) b,hfix p,dist_comm b p] at he
  have hside : dist p (U e) = dist p e :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (sub_left_inj.mp he)
  exact ⟨hfix e,hside,swap h rfl (hfix e) rfl hside hbpe heu⟩

end
end ZilberPink.Trace.Rectangle
