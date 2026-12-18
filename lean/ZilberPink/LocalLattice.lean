import ZilberPink.GraphDifferential
import ZilberPink.LatticeRecovery

/-!
# One local horizontal frame per point

On a smooth base it suffices to check the holomorphic filtration
and its transversality once at each point, in the preferred marking
and on a chart of the base dimension. Every plot factors locally
through that chart. The change to any other marking is constant
near the center.
-/

namespace ZilberPink.Coordinates

open Bundle Filter
open scoped Topology

variable {r d k : ℕ} {a : Fin r → ℤ} {H A : Vec d → Mat r}

/-- Pull back a horizontal filtration frame along a holomorphic
germ sending the center to the center. -/
theorem HorizontalFrame.of_factorization (hb : HorizontalFrame a H A)
    {F : Vec k → Mat r} {p : Vec k → Vec d} (hp : AnalyticAt ℂ p 0) (hp₀ : p 0 = 0)
    (he : F =ᶠ[𝓝 0] H ∘ p) : HorizontalFrame a F (A ∘ p) where
  analytic i j := (hb.analytic i j).comp_of_eq hp hp₀
  flags := by
    have ht : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [hp₀] using hp.continuousAt.tendsto
    filter_upwards [he, ht.eventually hb.flags] with t h h'
    rw [h]
    exact h'
  horizontal v j := by
    rw [tangent_comp_analytic hb.analytic hp hp₀, Function.comp_apply, hp₀]
    exact hb.horizontal (fderiv ℂ p 0 v) j

theorem columnSpace_mul (T B : Mat r) (s : Set (Fin r)) :
    columnSpace (T * B) s = T.mulVec '' columnSpace B s := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨B.mulVec u, ⟨u, hu, rfl⟩, Matrix.mulVec_mulVec ..⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, (Matrix.mulVec_mulVec ..).symm⟩

/-- Apply a fixed change of marking to a horizontal frame. -/
theorem HorizontalFrame.of_change (hb : HorizontalFrame a H A) {F : Vec d → Mat r}
    (T : Mat r) (hT : T.det ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, ∀ l, T.mulVec '' step a (H t) l = step a (F t) l) :
    HorizontalFrame a F (fun t => T * A t) := by
  have h : ∀ i j, AnalyticAt ℂ (fun _ : Vec d => T i j) 0 := fun _ _ => analyticAt_const
  refine ⟨analytic_mul_frame (A := fun _ => T) h hb.analytic, ?_, ?_⟩
  · filter_upwards [hb.flags, he] with t ht he'
    refine ⟨by rw [Matrix.det_mul]; exact mul_ne_zero hT ht.1, fun l => ?_⟩
    exact (columnSpace_mul T (A t) _).trans ((congrArg (T.mulVec '' ·) (ht.2 l)).trans (he' l))
  · intro v j
    have hz : tangent (fun _ : Vec d => T) v = 0 := by ext i l; simp [tangent]
    rw [tangent_mul_frame (A := fun _ => T) h hb.analytic, hz, zero_mul, add_zero, step, columnSpace_mul]
    exact ⟨_, hb.horizontal v j, rfl⟩

namespace LatticeAtlas

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {E : M.Points → Type*} [∀ x, AddCommGroup (E x)]
    [TopologicalSpace (TotalSpace (Fin r → ℤ) E)] (L : LatticeAtlas M r E)

/-- The derived integral matrix over the complex numbers, with
the inverse read from the reverse change of coordinates. -/
noncomputable def transition {i j x : X} (hi : x ∈ L.patch i) (hj : x ∈ L.patch j) :
    RationalChange r where
  l := (L.change i j x).map (Int.castRingHom ℂ)
  v := (L.change j i x).map (Int.castRingHom ℂ)
  lv := by rw [← Matrix.map_mul, L.cocycle i j i x hi hj hi, L.id_change i x hi]; simp
  vl := by rw [← Matrix.map_mul, L.cocycle j i j x hj hi hj, L.id_change j x hj]; simp
  l_rat u v := ⟨L.change i j x u v, by simp⟩
  v_rat u v := ⟨L.change j i x u v, by simp⟩

/-- One horizontal frame at each point, in its preferred marking.
The chart recovers every nearby point by holomorphic parameters. -/
structure LocalHodgeData (d : ℕ) extends L.PointData where
  chartFrame : ∀ x, ∃ (P : M.LocalPlot Set.univ x d) (B : Vec d → Mat r),
    HorizontalFrame label (H x ∘ P.g) B

variable {L}

/-- Transfer a horizontal frame along a plot to any marking
available at the center. -/
theorem PointData.change_frame (D : L.PointData) {i j : X} {f : Vec d → X}
    (hf : M.Plot f) (hi : f 0 ∈ L.patch i) (hj : f 0 ∈ L.patch j)
    (ha : HorizontalFrame D.label (D.H j ∘ f) A) :
    HorizontalFrame D.label (D.H i ∘ f) (fun t => (L.transition hi hj).l * A t) := by
  let e := L.transition hi hj
  apply ha.of_change e.l (Matrix.det_ne_zero_of_left_inverse e.vl)
  filter_upwards [hf.eventually_of_near (L.openPatch i _ hi), hf.eventually_of_near (L.openPatch j _ hj),
    hf.eventually_of_near (L.locallyConstant i j _ hi hj)] with t hti htj hconst l
  have hm : ∀ p, e.l.mulVec '' piece D.label (D.H j (f t)) p = piece D.label (D.H i (f t)) p := by
    intro p
    have hh := D.compatibility i j (f t) hti htj p
    rwa [hconst] at hh
  exact e.step_image (D.polarized j _ htj).basis (D.polarized i _ hti).basis hm l

/-- The local chart condition gives transversality along every
holomorphic plot, even in another marking. -/
theorem LocalHodgeData.frame_on_plot (D : L.LocalHodgeData d) {f : Vec k → X} (hf : M.Plot f)
    {i : X} (hi : f 0 ∈ L.patch i) : ∃ B, HorizontalFrame D.label (D.H i ∘ f) B := by
  obtain ⟨P, B, hb⟩ := D.chartFrame (f 0)
  obtain ⟨_, ha, he⟩ := P.factor hf (Eventually.of_forall fun _ => Set.mem_univ _)
  let p := P.q ∘ M.chart P.j ∘ f
  have hp : AnalyticAt ℂ p 0 := P.analytic.comp_of_eq ha rfl
  have he' : D.H (f 0) ∘ f =ᶠ[𝓝 0] (D.H (f 0) ∘ P.g) ∘ p :=
    he.mono fun _ h => congrArg (D.H (f 0)) h
  have hh := hb.of_factorization hp P.origin he'
  exact ⟨_, D.toPointData.change_frame hf hi (L.covers (f 0)) hh⟩

/-- Extend the preferred local chart condition to the full plot test. -/
def LocalHodgeData.toHodgeData (D : L.LocalHodgeData d) : L.HodgeData where
  toPointData := D.toPointData
  transversality _ _ _ hf hi := D.frame_on_plot hf hi.self_of_nhds

/-- On a smooth base the local plot can be taken to have the
dimension of the base. -/
def HodgeData.toLocal (D : L.HodgeData) (hs : M.SmoothOfDim d) : L.LocalHodgeData d where
  toPointData := D.toPointData
  chartFrame x := by
    obtain ⟨P⟩ := hs.exists_local_plot x
    have hi : P.g 0 ∈ L.patch x := by rw [P.center]; exact L.covers x
    exact ⟨P, D.transversality x d P.g P.plot (P.plot.eventually_of_near (L.openPatch x _ hi))⟩

/-- The conversions change only proof fields. -/
def localHodgeEquiv (L : LatticeAtlas M r E) (hs : M.SmoothOfDim d) :
    L.LocalHodgeData d ≃ L.HodgeData where
  toFun := LocalHodgeData.toHodgeData
  invFun D := D.toLocal hs
  left_inv _ := rfl
  right_inv _ := rfl

end LatticeAtlas

/-- Equivalent coordinate target with one local horizontal chart
in the preferred lattice marking at each point. -/
theorem strongFiniteness_iff_localLattice : StrongFiniteness ↔
    ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ) (M : ProjectiveModel X n),
      M.Smooth → ∀ (r : ℕ) (E : M.Points → Type) [∀ x, AddCommGroup (E x)]
      [TopologicalSpace (TotalSpace (Fin r → ℤ) E)] (L : LatticeAtlas M r E)
      (D : L.LocalHodgeData (Order.height (whole X)).toNat) (A : Set X),
      IsClosed A → LocusConclusion (L.variation D.toHodgeData).data A := by
  rw [strongFiniteness_iff_lattice]
  constructor
  · intro h X _ _ n M hm r E _ _ L D A hA
    exact h X n M hm r E L D.toHodgeData A hA
  · intro h X _ _ n M hm r E _ _ L D A hA
    exact h X n M hm r E L (D.toLocal hm.2) A hA

end ZilberPink.Coordinates
