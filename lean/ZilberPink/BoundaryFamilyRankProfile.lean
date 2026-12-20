import ZilberPink.BoundaryFamilyRankEnds
import ZilberPink.BoundaryFamilyRankLaurent
import ZilberPink.BoundaryFamilyRankReparam
import ZilberPink.InfinitesimalFiberValues

/-! The moving points, Laurent filtration and logarithmic residues
in a normalized split polynomial presentation. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Coordinates PlaneFlag PlaneVariation LogDegree ArithmeticKernel PathCover Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {n h r l : ℕ} {v : Vec h} {C : Specialization.Chart v n} {H : Data (Vec n) r}
  {P : Finset ℂ} {F : Vec n × ℂ → Mat r} {d : Fin r → ℤ}

structure SplitProfile (C : Specialization.Chart v n) (H : Data (Vec n) r)
    (P : Finset ℂ) (F : Vec n × ℂ → Mat r) (d : Fin r → ℤ) (l : ℕ) where
  u : Vec n → Fin l → ℂ
  pos : ∀ i, RegularOverAlgebraics C.g (fun t => u t i)
  center : Finset.univ.image (u 0) = P
  numerator : Vec n → PolMat r
  filtered : Vec n → PolMat r
  poly : PolyFrame C numerator
  flag : PolyFrame C filtered
  value : ∀ y z, F (y,z) = evaluate (filtered y) z
  fibers : ∀ᶠ y in 𝓝 0,
    let Q := Finset.univ.image (u y)
    H.D y = punctured Q ∧ Function.Injective (u y) ∧ H.Basis F y ∧
      Clears Q 1 (numerator y) (H.coeff y) ∧ Profile d ((l:ℤ)-1) (numerator y) ∧ NormalSplit Q (H.coeff y) d

namespace SplitProfile

variable (D : SplitProfile C H P F d l)

def points (y : Vec n) := Finset.univ.image (D.u y)

theorem exists_index (i : {p // p ∈ P}) : ∃ j, D.u 0 j = i.val := by
  have hi : i.val ∈ Finset.univ.image (D.u 0) := by rw [D.center];exact i.property
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp hi
  exact ⟨j,he⟩

def index (i : {p // p ∈ P}) := (D.exists_index i).choose

theorem index_spec (i : {p // p ∈ P}) : D.u 0 (D.index i) = i.val := (D.exists_index i).choose_spec

theorem index_surj : Function.Surjective D.index := by
  intro j
  have hj : D.u 0 j ∈ P := (congrArg (fun Q : Finset ℂ => D.u 0 j ∈ Q) D.center).mp
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact ⟨⟨_,hj⟩,D.fibers.self_of_nhds.2.1 (D.index_spec _)⟩

def motion : Motion H 0 P where
  pos i y := D.u y (D.index i)
  init := D.index_spec
  analytic i := (D.pos _).analyticAt C.analytic
  domain := by
    filter_upwards [D.fibers] with y hy z
    rw [hy.1]
    refine ⟨fun h i he => h (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,he⟩),fun h hn => ?_⟩
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hn
    obtain ⟨i,rfl⟩ := D.index_surj j
    exact h i he

def finiteMatrix (i : Fin l) (y : Vec n) :=
  (Equations.factor (D.u y) i)⁻¹ • evaluate (D.numerator y) (D.u y i)

theorem finite_eq (i : Fin l) {y : Vec n} (hy : Function.Injective (D.u y)) :
    D.finiteMatrix i y = residue (D.points y) (D.numerator y) (D.u y i) := by
  have h := Equations.map_factor (RingHom.id ℂ) (D.u y) hy i
  change Equations.factor (D.u y) i = poles ((D.points y).erase (D.u y i)) (D.u y i) at h
  rw [finiteMatrix,residue,h]

theorem regular_finite (i : Fin l) : ArithmeticKernel.Regular C (D.finiteMatrix i) := by
  have hr (s : Finset (Fin l)) : RegularOverAlgebraics C.g (fun t => ∏ j ∈ s, (D.u t i - D.u t j)) := by
    induction s using Finset.induction_on with
    | empty => simpa using regular_rat (C:=C) 1
    | insert j s hj ih => simpa only [Finset.prod_insert hj] using (regular_sub (D.pos i) (D.pos j)).mul ih
  have hn := Equations.factor_ne (RingHom.id ℂ) (D.u 0) D.fibers.self_of_nhds.2.1 i
  exact fun j k => ((hr (Finset.univ.erase i)).inv C.analytic.continuousAt hn).mul (D.poly.eval (D.pos i) j k)

def lastMatrix (y : Vec n) := indices d - topMatrix d l (D.numerator y)

theorem regular_last : ArithmeticKernel.Regular C D.lastMatrix := by
  intro i j
  have hi : RegularOverAlgebraics C.g (fun _ => indices d i j) := by
    simp only [indices,diagonal_apply]
    split_ifs
    · simpa using regular_rat (C:=C) (d i)
    simpa using regular_rat (C:=C) 0
  apply regular_sub hi
  simp only [topMatrix,topValue]
  split_ifs
  · exact (D.poly i j).coeff _
  simpa using regular_rat (C:=C) 0

end SplitProfile
end
end ZilberPink.Fuchsian.BoundaryFamily
