import ZilberPink.RealSamplingPiece

/-!
# Algebraic sampling with tests on a complex tuple and its conjugate
-/

namespace ZilberPink.Precision.RealSampling

open Filter Coordinates MvPolynomial PrimeChart Separation Locus
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {S : ℕ → Set (Vec n)}
variable {E G P : ℕ → Finset (JetRing (n+n))}

def pair (x : Vec n) : Vec (n+n) := Fin.append x (star x)

def complexPiece (E G P : Finset (JetRing (n+n))) : Set (Vec n) :=
  {w | (∀ p ∈ E, eval (pair w) p = 0) ∧
    (∀ p ∈ G, 0 ≤ (eval (pair w) p).re) ∧ ∀ p ∈ P, 0 < (eval (pair w) p).re}

private def coord (y : Vec (n+n)) : Vec n :=
  fun i => y (i.castAdd n) + y (i.natAdd n) * Complex.I

private def parts (x : Vec n) : Vec (n+n) :=
  Fin.append (fun i => ((x i).re : ℂ)) (fun i => ((x i).im : ℂ))

private theorem parts_real (w : Vec n) : star (parts w) = parts w := by
  funext i
  change star (parts w i) = parts w i
  induction i using Fin.addCases <;> simp only [parts,Fin.append_left,Fin.append_right] <;> simp

private theorem coord_parts (w : Vec n) : coord (parts w) = w := by
  funext i
  simp only [coord,parts,Fin.append_left,Fin.append_right,Complex.re_add_im]

private theorem coord_low (hu : Tendsto u (L : Filter ℕ) atTop) :
    PolynomialMap L u (fun _ => coord (n:=n)) := by
  classical
  have h : LowHeight L u (fun _ => (C Complex.I : JetRing (n+n))) := by
    apply lowHeight_const hu
    intro e
    rw [coeff_C]
    split
    · exact Gaussian.integralI.isAlgebraic
    exact isAlgebraic_zero
  intro i
  refine ⟨_,(lowHeight_X hu (i.castAdd n)).add ((lowHeight_X hu (i.natAdd n)).mul h hu) hu,?_⟩
  intro a w
  simp [coord]

theorem exists_complex_sample (hu : Tendsto u (L : Filter ℕ) atTop)
    (hE : LowHeightList L u E) (hG : LowHeightList L u G) (hP : LowHeightList L u P)
    (hx : ∀ᶠ a in (L : Filter ℕ), x a ∈ complexPiece (E a) (G a) (P a)) :
    ∃ y, Small L u y ∧ ∀ᶠ a in (L : Filter ℕ), y a ∈ connectedComponentIn (complexPiece (E a) (G a) (P a)) (x a) := by
  let f := fun (y : Vec (n+n)) => Fin.append (coord y) (star (coord (star y)))
  have hc := coord_low (n:=n) hu
  have hf : PolynomialMap L u (fun _ => f) := hc.append hc.conjugate
  have he {y : Vec (n+n)} (hy : star y = y) : f y = pair (coord y) := by simp only [f,pair,hy]
  let A := fun a => piece f (E a) (G a) (P a)
  let B := fun a => complexPiece (E a) (G a) (P a)
  have hm (a) : Set.MapsTo coord (A a) (B a) := by
    intro y hy
    change star y = y ∧ _ at hy
    rw [he hy.1] at hy
    exact hy.2
  have hz : ∀ᶠ a in (L : Filter ℕ), parts (x a) ∈ A a := by
    filter_upwards [hx] with a hx
    refine ⟨parts_real _,?_⟩
    rw [he (parts_real _),coord_parts]
    exact hx
  obtain ⟨y,hy,h⟩ := exists_component_sample hu hf hE hG hP hz
  refine ⟨fun a => coord (y a),hc.small hu hy,?_⟩
  filter_upwards [hz,h] with a hz h
  have hpre : IsPreconnected (coord '' connectedComponentIn (A a) (parts (x a))) :=
    isPreconnected_connectedComponentIn.image _ (hc.continuous a).continuousOn
  exact hpre.subset_connectedComponentIn ⟨parts (x a),mem_connectedComponentIn hz,coord_parts _⟩
    ((Set.image_mono (connectedComponentIn_subset _ _)).trans (hm a).image_subset) ⟨y a,h,rfl⟩

end
end ZilberPink.Precision.RealSampling
