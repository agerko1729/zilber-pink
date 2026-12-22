import ZilberPink.PointBounds.Monodromy
import ZilberPink.ABRInterior
import ZilberPink.FiniteUnion
import ZilberPink.GradingProjectorBound
import ZilberPink.RationalAdvanceColumn
import ZilberPink.RationalAdvanceMax
import ZilberPink.SmoothIntrinsicHeight

/-!
# Transporting an arbitrary grading certificate

The Lie space need not be the full point Lie algebra. The
integral transport carries the projector, grading and flag
from the point's marking along any path.
-/

namespace ZilberPink.Coordinates.RationalAdvance

open Matrix Set GradingProjector EndHodge
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {i y : B.X}

/-- Simultaneous transport preserves the quotient dimension for
every subspace, including subspaces without any group structure. -/
private theorem path_rank_transport (γ : Path (B.M.point y) (B.M.point i)) (R : Submodule ℂ (Mat r)) :
    let e := V.transportChange γ
    Filtered.rank (parabolicSpace V.label (V.transportedFrame γ).val) (R.map (sandwich e.l e.v)) =
      Filtered.rank (parabolicSpace V.label (V.H y y)) R := by
  let e := V.transportChange γ
  let A := parabolicSpace V.label (V.H y y)
  let C := parabolicSpace V.label (V.transportedFrame γ).val
  let f := sandwich e.l e.v
  have he (X : Mat r) : f X ∈ C ↔ X ∈ A := by
    have ht : ∀ p, e.l.mulVec '' step V.label (V.H y y) p = step V.label (V.transportedFrame γ).val p :=
      fun _ => (columnSpace_mul _ _ _).symm
    refine ⟨fun h => ?_,fun h => e.maps_parabolic ht h⟩
    change e.act X ∈ parabolic V.label (V.transportedFrame γ).val at h
    have h' := e.reverse.maps_parabolic (fun p => e.reverse_image (ht p)) h
    rwa [e.reverse_act] at h'
  have hs : Filtered.Strict f A C R := by
    apply le_antisymm
    · rintro _ ⟨X,⟨hx,ha⟩,rfl⟩
      exact ⟨⟨X,hx,rfl⟩,(he X).mpr ha⟩
    rintro _ ⟨⟨X,hx,rfl⟩,ha⟩
    exact ⟨X,⟨hx,(he X).mp ha⟩,rfl⟩
  exact (hs.rank_eq_image (fun X h => (he X).mp ((show f X = 0 from h.2).symm ▸ C.zero_mem))).symm

theorem path_cert (γ : Path (B.M.point y) (B.M.point i)) {N : ℕ} {s : ℤ} (h : Cert V y N s) :
    ∃ (R : Submodule ℂ (Mat r)) (P : Projector (form (V.Q i)) (subspace R)),
      RationalSpace R ∧ GradingLie.Closed R ∧ grade V.weight V.label (V.transportedFrame γ).val ∈ R ∧
      Filtered.rank (parabolicSpace V.label (V.transportedFrame γ).val) R ≤ s ∧
      ∃ d : ℤ, d ≠ 0 ∧ d.natAbs ≤ N ∧ FixedSpan.Integral ((d:ℂ) • P.val) := by
  obtain ⟨R,P,hr,hc,hg,ha,d,hd,hn,hp⟩ := h
  let e := V.transportChange γ
  let f := sandwich e.l e.v
  let S := R.map f
  have he : e.act '' (R : Set (Mat r)) = (S : Set (Mat r)) := rfl
  have hb := V.polarized y y (V.covers y)
  have ht := V.polarized_transportedFrame γ
  obtain ⟨P',_,hd'⟩ := P.exists_marked (V.transportChange_integral γ)
    hb.nondegenerate ht.nondegenerate (V.transportChange_isometry γ) he
  refine ⟨S,P',?_,?_,?_,(path_rank_transport V γ R).le.trans ha,d,hd,hn,hd' d hp⟩
  · rintro σ _ ⟨X,hX,rfl⟩
    refine ⟨_,hr σ X hX,?_⟩
    change e.l * X.map σ * e.v = (e.l * X * e.v).map σ
    rw [Matrix.map_mul,Matrix.map_mul,e.map_l_aut,show e.v.map σ = e.v from e.reverse.map_l_aut σ]
  · rintro _ ⟨X,hX,rfl⟩ _ ⟨Y,hY,rfl⟩
    refine ⟨_,hc X hX Y hY,?_⟩
    rw [map_sub]
    change e.act (X*Y) - e.act (Y*X) = _
    rw [e.act_mul,e.act_mul]
    rfl
  exact ⟨_,hg,e.act_grade V.weight hb.basis ht.basis (fun p => (columnSpace_mul _ _ _).symm)⟩

theorem near_cert_columns (x : B.X) :
    ∃ C : ℕ, B.M.Near x (fun y => ∀ (N : ℕ) (s : ℤ), Cert V y N s →
      ∃ Z : Fin (r*r) → Matrix (Fin r) (Fin r) ℤ,
        let S := Submodule.span ℂ (range (fun j => (Z j).map (Int.castRingHom ℂ)))
        (∀ i j k, ‖(Z i j k : ℂ)‖ ≤ (C*N:ℕ)) ∧
        RationalSpace S ∧ GradingLie.Closed S ∧ grade V.weight V.label (V.H x y) ∈ S ∧
        Filtered.rank (parabolicSpace V.label (V.H x y)) S ≤ s) := by
  obtain ⟨c,hc⟩ := column_bound V.weight V.label (V.Q x)
  let T := V.endomorphisms.endomorphisms
  obtain ⟨u,hu,h⟩ := T.near_weil_bound B.smooth (T.covers x)
  obtain ⟨U,hU⟩ := exists_nat_ge u
  have h₁ : 1 ≤ U := by exact_mod_cast hu.trans hU
  refine ⟨c*U,((V.openPatch x x (V.covers x)).and ((V.near_path_frame x).and h)).mono ?_⟩
  rintro y ⟨hy,⟨γ,hg',ha'⟩,hb⟩ N s hY
  obtain ⟨R,P,hr,hl,hg,ha,d,hd,hn,hi⟩ := path_cert V γ hY
  rw [hg'] at hg
  rw [ha'] at ha
  obtain ⟨Z,hZ,hZ'⟩ := hc _ U (V.polarized _ _ hy) h₁ (fun j => (hb j).trans hU)
    R P hr hl hg d hd hi
  refine ⟨Z,?_⟩
  dsimp only
  rw [hZ]
  exact ⟨fun i j k => (hZ' i j k).trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hn)),hr,hl,hg,ha⟩

end
end ZilberPink.Coordinates.RationalAdvance

/-!
# Families with bounded Lie denominator

On every irreducible container, a uniform denominator confines
the lower-rank members to a proper closed subset. Noetherian
induction applies to both special subvarieties and optima.
-/

namespace ZilberPink.Coordinates.RationalAdvance

open Set TopologicalSpace GradingProjector
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

theorem finite_with_rank_gains {A : Set B.X} (ha : IsClosed A) {U : Set (Subvariety B.X)}
    (hs : U ⊆ inside A)
    (hg : ∀ Z ∈ U, ∀ Y ∈ inside A, Z < Y → V.data.a Z < V.data.a Y)
    {N : ℕ} (hb : ∀ Z ∈ U, lieDenominator V Z ≤ N) : U.Finite := by
  letI := B.M.noetherian
  letI : WellFoundedLT (Subvariety B.X) :=
    StrictMono.wellFoundedLT (f:=fun Y : Subvariety B.X => (⟨Y,Y.isClosed⟩ : Closeds B.X))
      (fun _ _ h => h)
  let S := fun Y : Subvariety B.X => {Z ∈ U | Z ≤ Y}
  have hf (Y : Subvariety B.X) : Y ∈ inside A → (S Y).Finite := by
    induction Y using (wellFounded_lt (α:=Subvariety B.X)).induction with
    | h Y ih =>
      intro hY
      let D := {x : B.X | ∃ Z ∈ U, Z < Y ∧ x ∈ (Z : Set B.X)}
      have hd : D ⊆ Y := by
        rintro x ⟨Z,_,hz,hx⟩
        exact hz.le hx
      have hcert : Bound V Y D := by
        refine ⟨N,?_⟩
        rintro x ⟨Z,hz,hlt,hx⟩
        have h := hg Z hz Y hY hlt
        exact (cert V hx).mono (hb Z hz) (by omega)
      have hn := hcert.nonDense hd
      let T := maximalMembers (inside (closure D))
      have hlt (W : Subvariety B.X) (hw : W ∈ T) : W < Y :=
        lt_of_le_of_ne (hw.1.trans (closure_minimal hd Y.isClosed)) (fun e => hn (e ▸ hw.1))
      have hT : T.Finite := finite_maximalMembers_inside isClosed_closure
      refine ((hT.biUnion (fun W hw => ih W (hlt W hw) (Subset.trans (hlt W hw).le hY))).insert Y).subset ?_
      rintro Z ⟨hz,hzy⟩
      rcases hzy.eq_or_lt with rfl | h
      · exact mem_insert ..
      have hD : (Z : Set B.X) ⊆ closure D := fun _ hx => subset_closure ⟨Z,hz,h,hx⟩
      obtain ⟨W,hw,he⟩ := exists_maximal_inside isClosed_closure hD
      exact mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨W,hw,hz,he⟩)
  refine ((finite_maximalMembers_inside ha).biUnion (fun Y hY => hf Y hY.1)).subset ?_
  intro Z hZ
  obtain ⟨Y,hY,he⟩ := exists_maximal_inside ha (hs hZ)
  exact mem_iUnion₂.mpr ⟨Y,hY,hZ,he⟩

theorem finite_special_denominator (N : ℕ) :
    {Y ∈ V.data.special | lieDenominator V Y ≤ N}.Finite := by
  apply finite_with_rank_gains V isClosed_univ (fun _ _ => subset_univ _) _ (fun _ h => h.2)
  exact fun _ hz _ _ h => V.domain_lt_of_special_smooth B.smooth hz.1 h

theorem finite_optima_denominator {A : Set B.X} (ha : IsClosed A) (N : ℕ) :
    {Y ∈ optima V.data.e (inside A) | lieDenominator V Y ≤ N}.Finite := by
  apply finite_with_rank_gains V ha (fun _ h => h.1.1) _ (fun _ h => h.2)
  intro Z hz Y hY hlt
  have he := hz.1.2 Y hY hlt
  change V.data.a Z - sdim Z < V.data.a Y - sdim Y at he
  have hd := sdim_strictMono B.smooth.1 hlt
  omega

/-- The reverse comparison is qualitative here. The uniform
bound may depend on the input denominator cutoff. -/
theorem bounded_intrinsic_of_denominator (N : ℕ) :
    ∃ H : ℕ, ∀ Y : Subvariety B.X, lieDenominator V Y ≤ N → V.intrinsicHeight Y ≤ H := by
  obtain ⟨H,hH⟩ := ((finite_special_denominator V N).image V.intrinsicHeight).bddAbove
  refine ⟨H,fun Y hY => ?_⟩
  obtain ⟨Z,hZ,hle,hg⟩ := V.exists_special_above B.smooth.1 Y
  have hd : lieDenominator V Z ≤ lieDenominator V Y := by
    obtain ⟨z,hz,hm,P,d,hn,hi,he⟩ := lieDenominator_spec V Y
    exact lieDenominator_le V ⟨z,hle hz,hm.trans hg.symm,P,d,hn,hi,he⟩
  rw [V.intrinsicHeight_eq_of_group B.smooth hle hg.symm]
  exact hH ⟨Z,⟨hZ,hd.trans hY⟩,rfl⟩

end ZilberPink.Coordinates.RationalAdvance
