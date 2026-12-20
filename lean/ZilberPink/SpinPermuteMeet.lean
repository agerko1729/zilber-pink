import ZilberPink.SpinPermuteTilt
import ZilberPink.SpinPermuteFibers
import ZilberPink.SpinPermuteCoordinates
import ZilberPink.SpinSliceDense

/-! Loop-surjective oblique lines intersect every nonempty relative open of a divisor. -/

namespace ZilberPink.PathCover.SpinSlice

open Coordinates PolynomialOpen AffinePrincipal Separation.Nilpotence Function Filter Set Module
open scoped Topology
noncomputable section

variable {d : ℕ} {p : PrimeChart.Pol (d+1)}

variable (hp : p ≠ 0)

theorem slice_meeting {Y : Subvariety (obj p hp).X} (hd : sdim Y + 1 = (d+1:ℕ))
    {D : Set (obj p hp).X} (hD : IsClosed D) (hY : ¬ (Y : Set (obj p hp).X) ⊆ D)
    {E : Set (obj p hp).X} (hE : IsClosed E) (hn : E ≠ univ) :
    ∃ (L : AffineSlice p) (s t : ℂ) (w z : (obj p hp).X), L.Arithmetic ∧ L.vector s = vec p w ∧
      L.vector t = vec p z ∧ w ∉ E ∧ z ∈ (Y : Set (obj p hp).X) \ D := by
  let A := obj p hp
  let k := (Order.height Y).toNat
  have hk : k+1 = d+1 := by
    change (k:ℤ)+1 = d+1 at hd
    omega
  obtain ⟨T,hT,h₀,h⟩ := A.M.generic_immersedPlot Y
  have he : ¬ (Y : Set A.X) ⊆ D ∪ T := fun he =>
    (isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2 D T hD hT he).elim hY h₀
  obtain ⟨x,hx,he⟩ := Set.not_subset.mp he
  obtain ⟨B⟩ := h x hx (fun h => he (.inr h))
  let g : Vec k → Vec (d+1) := vec p ∘ B.g
  obtain ⟨hg,hi⟩ := immersed_vec (p:=p) B
  have hA : (fderiv ℂ g 0).toLinearMap.range ≠ ⊤ := by
    intro h
    have h' := LinearMap.finrank_range_le (fderiv ℂ g 0).toLinearMap
    rw [h,finrank_top,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin] at h'
    omega
  obtain ⟨v,hva,hvn,hv₀,hvp⟩ := transverse_direction hp _ hA
  have hv : ∀ᶠ s in 𝓝 (0 : Vec k), B.g s ∈ (Y : Set A.X) \ D := by
    refine B.lands.and (B.plot.eventually_of_near (A.M.near_of_isOpen hD.isOpen_compl ?_))
    rw [B.center]
    exact fun h => he (.inl h)
  have hgood : ∀ᶠ w in 𝓝 (g 0), ∃ t : ℂ, ∃ z ∈ (Y : Set A.X) \ D, w + t • v = vec p z := by
    rw [←parallel_open (g:=g) hk hg hi hvn,eventually_map]
    have hu : ∀ᶠ u : Vec k × ℂ in 𝓝 (0,0), B.g u.1 ∈ (Y : Set A.X) \ D :=
      (continuous_fst.tendsto ((0 : Vec k), (0 : ℂ))).eventually hv
    exact hu.mono fun u h => ⟨-u.2,B.g u.1,h,by simp [g]⟩
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hgood
  obtain ⟨w,hw,hw',_⟩ := exists_algebraic_off hp ho ⟨_,hu⟩ hE hn
  have hnear : ∀ᶠ u in 𝓝 w.val, ∃ z : A.X, vec p z = u ∧ z ∉ E := by
    have h := ScalarIncidence.to_vec (p:=p) (A.M.near_of_isOpen hE.isOpen_compl hw')
    simpa only [vec,back_into] using h
  let c := w.val 0 / v 0
  let y : Vec d := Fin.tail (w.val - c • v)
  let F : Vec d → Vec (d+1) := fun a => Fin.cons 0 a + c • v
  have hc : F y = w.val := by
    ext j
    cases j using Fin.cases
    · simp [F,c,hv₀]
    simp [F,y,Fin.tail]
  have ht : Tendsto F (𝓝 y) (𝓝 w.val) := by
    rw [←hc]
    exact ((continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i).add continuous_const).tendsto _
  obtain ⟨a,L,⟨hy,w',he,hwe⟩,hL,hL',ha⟩ := affine_slice_near hva hv₀ hvp
    (ht.eventually ((ho.eventually_mem hw).and hnear))
  obtain ⟨t,z,hz,hze⟩ := hU hy
  refine ⟨L,c,c+t,w',z,ha,?_,?_,hwe,hz⟩
  · simpa only [AffineSlice.vector,hL,hL'] using he.symm
  simpa only [AffineSlice.vector,hL,hL',add_smul,←add_assoc] using hze

end
end ZilberPink.PathCover.SpinSlice
