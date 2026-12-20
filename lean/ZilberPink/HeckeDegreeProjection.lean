import ZilberPink.HeckeDegreeGraph
import ZilberPink.RealSamplingCost

/-!
# Low systems in the image of a bounded algebraic component

At samples avoiding low tests, the implicit prime germ of the image
lifts to the graph on the given component. This yields a low equation
if the image does not contain a neighborhood of the value.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Precision MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n m : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u k : ℕ → ℕ} {Z : ℕ → Subvariety X} {x : ℕ → X} {j : Fin n}

local notation "K" => algebraicClosure ℚ ℂ
local notation "ι" => algebraMap K ℂ

private theorem onto_of_eq {z : ℕ → Vec m} {t : ℕ → Vec n} (H : Locus.MaximalSystem L u z)
    (N : Locus.MaximalSystem L u t) (i : Fin n ↪ Fin m) (hu : Tendsto u (L : Filter ℕ) atTop)
    (he : t = fun a => z a ∘ i) :
    ∀ᶠ a in (L : Filter ℕ), Locus.LocallyOnto i (z a) (H.prime a) (N.prime a) := by
  subst t
  exact H.exact_onto i N hu

variable [IrreducibleSpace X] {f : X → Vec m} (hM : M.StableOverAlgebraics)
    (hf : ∀ i, M.ScalarEquations (fun v => f v i) ι)
    (hu : Tendsto u (L : Filter ℕ) atTop) (hk : Subpower L k u)
    (hz : ∀ᶠ a in (L : Filter ℕ), Z a ∈ M.chartBounded (k a))
    (hx : M.AvoidsTests L u j Z x)
include hM hf hu hk hz hx

omit hf in
theorem AvoidsTests.image_locus_of_low_graph
    (hg : ∀ i {z : ℕ → Vec (m+n)} (G : Locus.MaximalSystem L u z) (b : Fin (n+1) ↪ Fin (m+n)),
      (∀ᶠ a in (L : Filter ℕ), M.rep (x a) j ≠ 0 ∧ z a ∘ b = Fin.cons (f (x a) i) (M.chart j (x a))) →
      ∀ᶠ a in (L : Filter ℕ), ∀ t ∈ PrimeChart.locus (G.prime a), ∀ y,
        M.rep y j ≠ 0 → Fin.tail (t ∘ b) = M.chart j y → t (b 0) = f y i)
    (N : Locus.MaximalSystem L u (f ∘ x)) :
    ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (f (x a)), w ∈ PrimeChart.locus (N.prime a) → w ∈ f '' (Z a : Set X) := by
  classical
  let E := fun a => M.chartRelations (Z a) j ((k a+1)^2)
  have hE : LowHeightList L u E := lowHeightList_of_tests hu ((hk.add hu (subpower_const hu 1)).pow 2)
    (.of_forall fun a p hp => (M.mem_chartRelations.mp hp).1)
  have hm : ∀ᶠ a in (L : Filter ℕ), Z a ∈ maximalMembers (inside (M.chartCut j (E a))) := by
    filter_upwards [hz,hx.mem] with a hz hx
    exact M.component_chartRelations hz hx.1 hx.2
  let l : Fin m ↪ Fin (m+n) := Fin.castAddEmb n
  let r : Fin n ↪ Fin (m+n) := Fin.natAddEmb m
  let t := fun a => Fin.append (f (x a)) (M.chart j (x a))
  have hl a : t a ∘ l = f (x a) := funext fun _ => Fin.append_left ..
  have hr a : t a ∘ r = M.chart j (x a) := funext fun _ => Fin.append_right ..
  obtain ⟨B⟩ := Locus.exists_maximalSystem hu (M.chart j ∘ x)
  obtain ⟨G⟩ := Locus.exists_maximalSystem hu t
  have hg (i : Fin m) : ∀ᶠ a in (L : Filter ℕ), ∀ w ∈ PrimeChart.locus (G.prime a), ∀ y,
      M.rep y j ≠ 0 → w ∘ r = M.chart j y → w (l i) = f y i := by
    have hi : l i ∉ range r := by
      rintro ⟨s,he⟩
      have hh : m+s.val = i.val := congrArg Fin.val he
      omega
    let b : Fin (n+1) ↪ Fin (m+n) := ⟨Fin.cons (l i) r,Fin.cons_injective_iff.mpr ⟨hi,r.injective⟩⟩
    have hb (v : Vec (m+n)) : v ∘ b = Fin.cons (v (l i)) (v ∘ r) := Fin.comp_cons ..
    have ht : ∀ᶠ a in (L : Filter ℕ), M.rep (x a) j ≠ 0 ∧ t a ∘ b = Fin.cons (f (x a) i) (M.chart j (x a)) := by
      filter_upwards [hx.mem] with a ha
      exact ⟨ha.2,by rw [hb,hr,show t a (l i) = f (x a) i from congrFun (hl a) i]⟩
    filter_upwards [hg i G b ht] with a he w hw y hy heq
    exact he w hw y hy (by rw [hb,Fin.tail_cons,heq])
  have hc : Continuous (fun w : Vec (m+n) => w ∘ r) := continuous_pi fun i => continuous_apply (r i)
  filter_upwards [hx.mem,hx.prime_eq B hu hM hE hm,onto_of_eq G N l hu (funext fun a => (hl a).symm),
    B.exact_projection_mem G r hu (.of_forall fun a => (hr a).symm),eventually_all.mpr hg]
    with a ha hB ho hG hg
  have hp := M.eventually_affinePiece j (Z a) ⟨x a,ha.1,ha.2⟩ ha.2
  have ht : Tendsto (fun w : Vec (m+n) => w ∘ r) (𝓝 (t a)) (𝓝 (M.chart j (x a))) := by
    rw [← hr a]
    exact hc.continuousAt.tendsto
  have h := ho _ (ht.eventually hp)
  rw [hl a] at h
  filter_upwards [h] with w hw hn
  obtain ⟨v,hv,hvG,rfl⟩ := hw hn
  obtain ⟨y,hy,hyj,he⟩ := hv (fun p h => (eval_rename _ _ _).symm.trans (hvG _ (hG p (hB.symm ▸ h))))
  exact ⟨y,hy,funext fun i => (hg i v hvG y hyj he.symm).symm⟩

theorem AvoidsTests.image_locus (N : Locus.MaximalSystem L u (f ∘ x)) :
    ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (f (x a)), w ∈ PrimeChart.locus (N.prime a) → w ∈ f '' (Z a : Set X) := by
  exact AvoidsTests.image_locus_of_low_graph hM hu hk hz hx (fun i {_} G b h => (hf i).low_graph hu G b h) N

theorem AvoidsTests.image_equation (he : ∀ᶠ a in (L : Filter ℕ), f '' (Z a : Set X) ∉ 𝓝 (f (x a))) :
    ∀ᶠ a in (L : Filter ℕ), ∃ p ∈ tests (Fin m) (u a), p ≠ 0 ∧ eval (f (x a)) p = 0 := by
  obtain ⟨N⟩ := Locus.exists_maximalSystem hu (f ∘ x)
  filter_upwards [AvoidsTests.image_locus hM hf hu hk hz hx N,he,N.system.zero,
    eventually_all.mpr (fun i => (N.system.low i).eventually_tests)] with a ht he h₀ hb
  by_contra! hn
  apply he
  filter_upwards [ht,(N.chart a).locus_iff h₀] with w hw hw'
  apply hw (hw'.mpr ?_)
  intro i hi
  have hp : N.p a i = 0 := by
    by_contra hp
    exact hn _ (hb i) hp (h₀ i hi)
  rw [hp,map_zero]

theorem AvoidsTests.image_small (he : ∀ᶠ a in (L : Filter ℕ), ∀ y ∈ (Z a : Set X), f y = f (x a)) :
    RealSampling.Small L u (f ∘ x) := by
  obtain ⟨N⟩ := Locus.exists_maximalSystem hu (f ∘ x)
  apply RealSampling.small_of_singleton N hu
  filter_upwards [AvoidsTests.image_locus hM hf hu hk hz hx N,he] with a ht he w hw
  funext i
  let p := MvPolynomial.X i - C (f (x a) i)
  have hp : p ∈ (N.prime a).asIdeal := by
    by_contra hp
    obtain ⟨v,⟨hv,hn⟩,h⟩ := ((PrimeChart.frequently_mem_locus_ne _ (N.chart a).center_mem hp).and_eventually ht).exists
    obtain ⟨y,hy,rfl⟩ := h hv
    simp [p,he y hy] at hn
  exact sub_eq_zero.mp (by simpa [p,Function.comp_apply] using hw p hp)

end
end ZilberPink.Coordinates.ProjectiveModel
