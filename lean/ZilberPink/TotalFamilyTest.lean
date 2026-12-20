import ZilberPink.TotalFamilyFixed
import ZilberPink.TotalFamilySteps
import ZilberPink.TotalFamilyField

/-! A test for vanishing using only the returned matrices and the
filtration at the ordinary marking. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Filter Set Coordinates Matrix Infinitesimal BoundaryFamily PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
  {H : BoundaryFamily.Data E r} {s : E} {F U W : E × ℂ → Mat r} {z : ℂ} {Γ : Subgroup (RationalChange r)}

open PlaneVariation HiggsGerm
variable {P : Finset ℂ} {p : Pole P} {V : Variation (AffineLine.model P) r}
  {x : punctured P} {R : Realization V (H.coeff s)} {J : V.EndBasis (line P) p}
  {g : E → ℂ → ℂ} {T : ℂ × E → Mat r}

open EndHodge

def Test (H : BoundaryFamily.Data E r) (F : E × ℂ → Mat r) (a : Fin r → ℤ) (s : E) :=
  ∀ X : Mat r, (∀ M, H.reaches s H.x M → Commute ((H.L s)⁻¹ * M) X) →
    X ∈ endFiltration a ((H.L s)⁻¹ * F (s,H.x)) 1 → X = 0

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem group_at_center (h : Center H s F x R) (X : Mat r) :
    (∀ M, H.reaches s H.x M → Commute ((H.L s)⁻¹ * M) X) ↔
    ∀ e ∈ V.monodromyGroup (AffineLine.of x.val x.property), Commute e.l X := by
  have ha : AnalyticOnNhd ℂ (H.coeff s) (punctured P) := fun _ hz => R.analytic_connection hz
  have he (γ : Path x x) : (mark R x)⁻¹ * (linearTable ha).transport.move γ (mark R x) =
      V.loopMatrices (AffineLine.classicalLine P) x (.fromPath (.mk γ)) := by
    rw [←returnMatrix_eq_transport ha]
    exact R.returnMatrix_eq_betti γ
  unfold BoundaryFamily.Data.reaches
  rw [h.domain,h.base,h.initial]
  constructor
  · intro hf e he'
    obtain ⟨g,hg⟩ := (V.loopMatrices_range (AffineLine.classicalLine P) x).superset ⟨e,he',rfl⟩
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (.mk γ) = g at hγ
    rw [←hg,←hγ,←he]
    exact hf _ (reach_move ha γ (mark R x))
  rintro hf M ⟨_,_,γ,f,hf',h₀,h₁⟩
  have hm : (linearTable ha).transport.move γ (mark R x) = M := by rw [←h₀,(linearTable ha).endpoint hf',h₁]
  rw [←hm,he,V.loopMatrices_path]
  exact hf _ ⟨_,rfl⟩

theorem fixed_end_iff {y : AffineLine.Space P} (u : Vec (r*r)) :
    Fixed V.endomorphisms y u ↔ ∀ e ∈ V.monodromyGroup y, Commute e.l (unpack u) := by
  have he (γ : Path ((AffineLine.model P).point y) ((AffineLine.model P).point y)) :
      (V.endomorphisms.transportChange γ).l.mulVec u = u ↔ Commute (V.transportChange γ).l (unpack u) := by
    let e := V.transportChange γ
    rw [←(unpackEquiv r).injective.eq_iff,V.end_transport]
    change unpack ((action e.l).mulVec u) = unpack u ↔ Commute e.l (unpack u)
    rw [action,unpack_mulVec,inv_eq_right_inv e.lv]
    exact (e.act_eq_self_iff_commute _).trans ⟨Commute.symm,Commute.symm⟩
  constructor
  · rintro hu _ ⟨γ,rfl⟩
    exact (he γ).mp (hu _ ⟨γ,rfl⟩)
  rintro hu _ ⟨γ,rfl⟩
  exact (he γ).mpr (hu _ ⟨γ,rfl⟩)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem test_iff (h : Center H s F x R) :
    Test H F V.label s ↔ NoHighFixed V.endomorphisms (AffineLine.of x.val x.property) := by
  let y := AffineLine.of x.val x.property
  have hh := (h.flags.flat_steps y).self_of_nhds.2
  rw [line_coord] at hh
  have hs : ∀ p, step V.label ((H.L s)⁻¹ * F (s,H.x)) p = step V.label (V.H y y) p := by
    rw [h.base,h.initial]
    exact hh
  have hd := (V.polarized _ _ (V.covers y)).basis
  unfold Test
  simp only [endFiltration_eq hs,group_at_center h]
  constructor
  · intro hf u hu hp
    apply (unpackEquiv r).injective
    rw [map_zero]
    exact hf _ ((fixed_end_iff u).mp hu) ((step_iff hd _ _).mp hp)
  intro hf X hX hp
  have h' : Fixed V.endomorphisms y (pack X) := (fixed_end_iff _).mpr (by rwa [unpack_pack])
  have hu : pack X ∈ step V.endomorphisms.label (V.endomorphisms.H y y) 1 :=
    (step_iff hd _ _).mpr (by rwa [unpack_pack])
  have he := congrArg (unpackEquiv r) (hf _ h' hu)
  rw [map_zero] at he
  exact (unpack_pack X).symm.trans he

end
end ZilberPink.Fuchsian.TotalFamily
