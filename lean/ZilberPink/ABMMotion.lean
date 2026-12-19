import ZilberPink.ABMGerms
import ZilberPink.ABMSample
import ZilberPink.ABMChart
import ZilberPink.ABHGrowth

/-!
# Sector samples with affine comparison germs

Fix a sector and a bound on depth before enlarging
the scale to absorb the marked height. The new samples
are allowed to depend on the enlarged scale.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Precision Tensor
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r}
    {K : Type} [TopologicalSpace K] {k : ℕ} {x : X}
    {I : Ultrafilter ℕ} {Z : ℕ → Subvariety X} {u : ℕ → ℕ} {g : ℝ}

def AffineGerms.InSector (D : V.AffineGerms I u g Z)
    (S : HolomorphicSector M x K k) (b : ℕ → X) (c m : ℕ) : Prop :=
  (∀ i, Negligible I (V.intrinsicScale ∘ Z) c (fun a => M.chart D.j (b a) i - M.chart D.j (D.y a) i)) ∧
  ∀ᶠ a in (I : Filter ℕ), M.rep (b a) D.j ≠ 0 ∧ D.y a ∈ (Z a : Set X) ∧ M.rep (D.y a) D.j ≠ 0 ∧
    ∃ (p : K) (z : Vec k) (γ : Path (M.point (D.y a)) (M.point x)),
      S.lift (p,z) = ⟨M.point (D.y a),.mk γ.symm⟩ ∧ (∀ i, 1 ≤ (z i).im) ∧
      1+‖z‖ ≤ (V.intrinsicScale (Z a):ℝ)^m ∧ (frameValue D.S (D.x a)).det ≠ 0 ∧
      ∀ i, step V.label (frameValue D.S (D.x a)) i = step V.label (V.transportedFrame γ).val i

def HasSectorGerms (V : Variation M r) (I : Ultrafilter ℕ) (Z : ℕ → Subvariety X)
    (b : ℕ → X) (c : ℕ) : Prop :=
  ∃ (x : X) (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (k : ℕ)
    (S : HolomorphicSector M x K k) (m : ℕ), ∀ d : ℕ, ∃ e : ℕ, d ≤ e ∧
      ∃ g : ℝ, (c:ℝ) ≤ g ∧ ∃ D : V.AffineGerms I (fun a => V.intrinsicScale (Z a)^e) g Z,
        D.InSector S b c m

theorem HasSectorGerms.affineWithinPower {c : ℕ} {b : ℕ → X} (h : V.HasSectorGerms I Z b c)
    (hs : M.Smooth) (hu : Tendsto (V.intrinsicScale ∘ Z) (I : Filter ℕ) atTop)
    (hb : ∀ᶠ a in (I : Filter ℕ),
      M.SeparatedTests (Z a) (V.intrinsicScale (Z a)) ((V.intrinsicScale (Z a):ℝ)^c) (b a)) :
    V.HasAffineWithinPower I Z := by
  obtain ⟨x,K,hK,hK',k,S,m,hh⟩ := h
  letI := hK
  letI := hK'
  obtain ⟨d,hd,hD⟩ := V.sector_sample_of_depth hs S m
  obtain ⟨e,he,g,hg,D,hcl,hy⟩ := hh d
  let u := V.intrinsicScale ∘ Z
  let v := fun a => u a ^ e
  have he' := hd.trans_le he
  have hv (a) : u a ≤ v a := Nat.le_self_pow he'.ne' _
  have ht : Tendsto v (I : Filter ℕ) atTop :=
    tendsto_atTop.mpr fun t => (hu.eventually (eventually_ge_atTop t)).mono fun a ha => ha.trans (hv a)
  have hb' : M.BaseSamples I v g D.j Z D.y :=
    ProjectiveModel.baseSamples_move_of_power_scale hu hb (hy.mono fun _ h => h.1)
      (hy.mono fun _ h => ⟨h.2.1,h.2.2.1⟩) hcl hg he' (.of_forall fun a => ⟨hv a,le_rfl⟩)
  refine ⟨v,g,e,ht,(Nat.cast_nonneg _).trans hg,.of_forall fun _ => le_rfl,
    D.exists_input (a₀ := x) hb' ?_⟩
  filter_upwards [hy,hu.eventually hD,hu.eventually (eventually_ge_atTop 1)] with a ha hD h₁
  obtain ⟨_,hya,_,p,z,γ,hγ,hz,hz',hb,hf⟩ := ha
  have hi : V.intrinsicHeight (Z a) ≤ u a :=
    (le_max_right ..).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨H,hH,hh,hr,ho⟩ := hD _ _ _ _ _ hγ hz hz' hya hi
  exact ⟨H,hH,hh.trans (pow_le_pow_right₀ h₁ he),hr,mem_orbitFrames_of_step_eq hb hf ho⟩

end
end ZilberPink.Coordinates.Variation
