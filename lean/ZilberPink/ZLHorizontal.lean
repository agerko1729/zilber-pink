import ZilberPink.ZLOmega
import ZilberPink.ZLPatch

/-!
# One fixed low matrix for nearby samples and representatives

On a horizontal graph it kills all velocities. At a representative
on the graph it supplies the kernel test on the implicit germ.
-/

namespace ZilberPink.Coordinates

open Filter Precision Separation MvPolynomial
open scoped Topology
noncomputable section

variable {d n r : ℕ}

private theorem pack_differential {b : Vec d → Vec n} {c : Vec d → Mat r} {t : Vec d}
    (hb : AnalyticAt ℂ b t) (hc : ∀ i j, AnalyticAt ℂ (fun t => c t i j) t) (u : Vec d) :
    fderiv ℂ (fun v => FrameTuple.pack (b v) (c v)) t u =
      FrameTuple.pack (fderiv ℂ b t u) (derivativeAt c t u) := by
  have ha := (FrameTuple.analytic_pack hb hc).differentiableAt
  funext k
  have he := DFunLike.congr_fun (fderiv_apply ha k) u
  change _ = fderiv ℂ (fun v => FrameTuple.pack (b v) (c v)) t u k at he
  rw [← he]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [FrameTuple.pack,Fin.append_left,fderiv_apply hb.differentiableAt]
    rfl
  simp only [FrameTuple.pack,Fin.append_right]
  rfl

private theorem recenter_with_matrix {b : Vec d → Vec n} {c S : Vec d → Mat r} (D : BaseDeRham b c S) :
    ∀ᶠ v in 𝓝 (0 : Vec d), ∃ E : BaseDeRham (fun t => b (v+t)) (fun t => c (v+t)) (fun t => S (v+t)),
      E.Γ 0 = D.Γ v := by
  have hf := eventually_all.mpr fun i => eventually_all.mpr fun j => (D.flagRegular i j).recenter
  have hΓ := eventually_all.mpr fun k => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (D.connectionRegular k i j).recenter
  filter_upwards [hf,hΓ,D.horizontal.eventually_nhds] with v hf' hΓ' hh
  have ht : Tendsto (fun t : Vec d => v+t) (𝓝 0) (𝓝 v) := by
    simpa only [add_zero] using (continuous_const_add v).tendsto (0 : Vec d)
  refine ⟨⟨fun t => D.Γ (v+t),hf',hΓ',?_⟩,congrArg D.Γ (add_zero v)⟩
  filter_upwards [ht.eventually hh] with t h a
  rw [derivativeAt_shift,fderiv_comp_add_left]
  exact h a

namespace Variation.ArithmeticPatch

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

def packedGraph (t : Vec d) : Vec (n+r*r) := FrameTuple.pack (M.chart L.j (L.g t)) (D.c t)

theorem exists_low_horizontal :
    ∃ A : Matrix (Fin (r*r)) (Fin (n+r*r)) (JetRing (n+r*r)),
      (∀ (l : Filter ℕ) (u : ℕ → ℕ), Tendsto u l atTop → LowMatrix l u (fun _ => A)) ∧
      ∀ᶠ t in 𝓝 (0 : Vec d),
        (∀ u, (A.map (eval (D.packedGraph t))).mulVec (fderiv ℂ D.packedGraph t u) = 0) ∧
        ∀ (w : Vec n), L.q w = t → M.chart L.j (L.g t) = w →
          ∀ (h : D.Shift (L.q w)) (hq : AnalyticAt ℂ L.q w) (s : Finset (Fin (n+r*r)))
            (p : PolyField (n+r*r)) (_ : Locus.Chart s p (D.lift w)) (P : Matrix (Fin n) (Fin (n+r*r)) ℂ),
            (∀ v, P.mulVec v = FrameTuple.base n r v) → (D.frameChart h hq).Projects s p P →
              (D.frameChart h hq).AffineRows s p (A.map (eval (D.lift w))) P := by
  obtain ⟨A,hA,h⟩ := D.deRham.polynomial_rows
  refine ⟨A,fun _ _ hu => lowMatrix_of_entries hu (fun i j => lowHeight_const hu (hA i j)),?_⟩
  have hb := L.plot.analytic_chart L.chart.self_of_nhds
  have hc := eventually_all.mpr fun i => eventually_all.mpr fun j => (D.analytic i j).eventually_analyticAt
  filter_upwards [h,D.deRham.horizontal,hb.eventually_analyticAt,hc,recenter_with_matrix D.deRham]
    with t h hh hb hc hE
  constructor
  · intro u
    apply (h _).mpr
    have he : fderiv ℂ D.packedGraph t u =
        FrameTuple.pack (fderiv ℂ (M.chart L.j ∘ L.g) t u) (derivativeAt D.c t u) :=
      pack_differential hb hc u
    rw [he,FrameTuple.matrix_pack,FrameTuple.base_pack,hh,neg_add_cancel]
  intro w hw he h' hq s p C P hP hp
  subst t
  obtain ⟨E,hE⟩ := hE
  apply D.affineRows h' hq C hp E
  intro v hv
  rw [hP,hE]
  apply (h v).mp
  simpa only [Function.comp_apply,he,lift] using hv

end Variation.ArithmeticPatch
end
end ZilberPink.Coordinates
