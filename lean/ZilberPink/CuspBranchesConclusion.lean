import ZilberPink.CuspBranchesEquation
import ZilberPink.CuspBalanceConclusion
import ZilberPink.CorrespondencePointCurves

/-!
# The Legendre square on curves with several cusp branches

Oblique factors may have different orders and repeated roots.
The finite limiting coordinates along axis factors must be singular
moduli. A strict interior bound on the remainder suffices.
-/

namespace ZilberPink.Legendre.PeriodSquare

open Coordinates AffineLine CM Function Set CuspBranches
noncomputable section

variable {C : Subvariety Plane}

private theorem axis_finite (hc : sdim C ≤ 1) (ha : pair.data.a C = 2) (i : Fin 2)
    {x : ℂ} (hx : x ∈ exceptional) : {z ∈ (C : Set Plane) | coords z i = x}.Finite := by
  have hh : IsClosed {z | coords z i = x} := by
    have he : {z | coords z i = x} = zeros (MvPolynomial.X i - MvPolynomial.C x) := by
      ext z
      change coords z i = x ↔ MvPolynomial.eval (coords z) (MvPolynomial.X i - MvPolynomial.C x) = 0
      rw [map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero]
    rw [he]
    exact closed_zeros _
  refine M.finite_proper_curve hc (C.isClosed.inter hh) inter_subset_left fun h => ?_
  obtain ⟨z,hz,he⟩ := (pair.domain_isGreatest C).1
  have hk : coords z i ∈ exceptional := by rw [(h hz).2]; exact hx
  have hl : pair.pointOrbitRank z ≤ 1 := by
    rw [pointRank_eq,pairRank_le_one_iff]
    fin_cases i
    · exact .inl hk
    exact .inr (.inl hk)
  omega

theorem finite_controlled (hc : sdim C ≤ 1) (ha : pair.data.a C = 2) (b : ℕ) :
    {z ∈ (C : Set Plane) ∩ simultaneous | Controlled b (coord z.fst) (coord z.snd)}.Finite := by
  have hv (i : Fin 2) := (finite_discIndex b).biUnion fun _ hx => axis_finite hc ha i hx.1
  have hm := (finite_Ioc 0 b).biUnion fun k hk => finite_atDet hk.1 hc ha
  refine ((hv 0).union ((hv 1).union hm)).subset ?_
  rintro z ⟨⟨hz,hx,hy⟩,h⟩
  rcases h with h | h | ⟨k,hk,hb,hc'⟩
  · exact .inl (mem_iUnion₂.mpr ⟨_,⟨hx,h⟩,hz,rfl⟩)
  · exact .inr (.inl (mem_iUnion₂.mpr ⟨_,⟨hy,h⟩,hz,rfl⟩))
  exact .inr (.inr (mem_iUnion₂.mpr ⟨k,⟨hk,hb⟩,hz,hc'⟩))

variable {I : Type} [Fintype I] {d e : I → ℕ} {u : I → ℂ} {P Q : Polynomial ℂ} {R : AtInfinity.Bivar}

theorem finite_simultaneous_of_branches (h : Admissible d e u P Q R)
    (hr : ∀ z ∈ (C : Set Plane) ∩ simultaneous,
      AtInfinity.value (relation d e u P Q R) (jInvariant (coord z.fst)) (jInvariant (coord z.snd)) = 0)
    (hc : sdim C ≤ 1) (ha : pair.data.a C = 2) : ((C : Set Plane) ∩ simultaneous).Finite := by
  obtain ⟨b,hb⟩ := h.controlled
  exact (finite_controlled hc ha b).subset fun z hz => ⟨hz,hb _ hz.2.1 _ hz.2.2 (hr z hz)⟩

theorem finite_optima_of_branches (h : Admissible d e u P Q R)
    (hr : ∀ z ∈ (C : Set Plane) ∩ simultaneous,
      AtInfinity.value (relation d e u P Q R) (jInvariant (coord z.fst)) (jInvariant (coord z.snd)) = 0) :
    (optima pair.data.e (inside (C : Set Plane))).Finite :=
  (finite_optima_iff C).mpr (finite_simultaneous_of_branches h hr)

variable {T : ModelObj} {f : T.X → Plane} (hf : T.M.RegularInCharts M f)

theorem finiteOptima_of_branches (h : Admissible d e u P Q R)
    (hr : ∀ t, AtInfinity.value (relation d e u P Q R) (jInvariant (coord (f t).fst)) (jInvariant (coord (f t).snd)) = 0) :
    (pair.pullback hf).FiniteOptima := by
  let H := relation d e u P Q R
  have hh : ∀ z ∈ (hf.imageClosure (whole T.X) : Set Plane),
      AtInfinity.value H (jInvariant (coords z 0)) (jInvariant (coords z 1)) = 0 :=
    closure_minimal (image_subset_iff.mpr (fun t _ => hr t)) (closed_j_relation H 0 1)
  exact finiteOptima_map hf fun _ hc => finite_simultaneous_of_branches h (fun z hz => hh z (hc hz.1))

theorem zilberPink_of_branches (h : Admissible d e u P Q R)
    (hr : ∀ t, let x := jInvariant (coord (f t).fst); let y := jInvariant (coord (f t).snd)
      P.eval x * Q.eval y * (∏ i, (x^d i - u i*y^e i)) = AtInfinity.value R x y) :
    (pair.pullback hf).PullbackZilberPink := by
  apply ((pair.pullback hf).pullbackZilberPink_iff).mpr
  apply finiteOptima_of_branches hf h
  intro t
  rw [value_relation,sub_eq_zero]
  exact hr t

end
end ZilberPink.Legendre.PeriodSquare
