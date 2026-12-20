import ZilberPink.SpinGlobalForm
import ZilberPink.ACXRealization
import ZilberPink.FlatFormPresentation

/-!
# Independence of the realization in the infinitesimal equation

Two logarithmic realizations of the same variation are
related by a regular horizontal gauge. Its logarithmic
arithmetic velocity both transports the trace primitive
and corrects the conjugated matrix solution.
-/

namespace ZilberPink.Fuchsian.Infinitesimal

open Filter Coordinates Matrix AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F : ℂ → Mat r} {V : Variation (model P) r}

theorem regular_between (C : Realization V A) (D : Realization V B)
    (ha : LogarithmicEnds P A) (hb : LogarithmicEnds P B) :
    ∃ G, Horizontal P A B G ∧ Regular P G ∧ ∀ t ∉ P, (G t).det ≠ 0 := by
  let J := fun _ : Space P => LinearEquiv.refl ℂ (Vec r)
  have h (i j : Fin r) : ∃ q : ℚ, (q:ℂ) = (Pi.single j (1:ℂ) : Vec r) i :=
    ⟨if i = j then 1 else 0,by rw [Pi.single_apply]; split_ifs <;> simp⟩
  have hJ : V.RationalFiltered V J :=
    ⟨fun _ => h,fun _ => h,fun x => (V.openPatch _ _ (V.covers x)).mono fun _ ht => ⟨ht,ht,fun _ => rfl⟩,
      fun _ _ => Set.image_id _,fun _ _ => Set.image_id _⟩
  have he := C.gauge_horizontal D J hJ
  refine ⟨C.gauge D J,he,he.regular_of_logarithmicEnds ha hb,fun t ht hn => ?_⟩
  have hi : D.gauge C (fun y => (J y).symm) t * C.gauge D J t = 1 := C.gauge_inverse D J (of t ht)
  have hh := congrArg Matrix.det hi
  rw [det_mul,hn,mul_zero,det_one] at hh
  exact zero_ne_one hh

variable (δ : ArithmeticDerivation)

theorem tracePrimitive_logarithmic (C : Realization V A) (ha : LogarithmicEnds P A) :
    TracePrimitive P (arithVel δ A) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Space P))
  obtain ⟨d,w,D,_,_,_,_,hd,_⟩ := Equations.filtered_presentation V ⟨coord x,coord_notMem x⟩
  obtain ⟨b,hb⟩ := tracePrimitive_fitted δ D hd.fitted
  obtain ⟨G,hg,hr,hi⟩ := regular_between C D ha hd.fitted.logarithmicEnds
  refine ⟨fun t => b t - (arithVel δ G t * (G t)⁻¹).trace,fun t ht => ?_⟩
  have he := trace_gauge δ hg hr ht (C.analytic_connection ht).differentiableAt (D.analytic_connection ht).differentiableAt (hi t ht)
  exact ((hb t ht).sub he).congr_deriv (by abel)

theorem transfer_solution (C : Realization V A) (D : Realization V B)
    (ha : LogarithmicEnds P A) (hb : LogarithmicEnds P B) (h : Solution P A (arithVel δ A) F) :
    ∃ H, Solution P B (arithVel δ B) H := by
  obtain ⟨G,hg,hr,hi⟩ := regular_between C D ha hb
  refine ⟨fun t => arithVel δ G t * (G t)⁻¹ + G t * F t * (G t)⁻¹,fun t ht => ?_⟩
  have he := gauge_velocity δ hg hr ht (C.analytic_connection ht).differentiableAt (D.analytic_connection ht).differentiableAt (hi t ht)
  have hh := (h t ht).transport (hg t ht) (hi t ht)
  apply (he.add hh).congr_deriv
  simp only [mul_add,add_mul]
  abel

theorem localCorrections_iff_solution (C : Realization V A) (ha : LogarithmicEnds P A) :
    LocalCorrections P A (arithVel δ A) ↔ ∃ F, Solution P A (arithVel δ A) F := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := tracePrimitive_logarithmic δ C ha
    exact h.solution (fun _ ht => C.analytic_connection ht)
      (fun _ ht => arithVel_analytic δ (C.regular_of_logarithmicEnds ha) ht) hb
  rintro ⟨F,hf⟩
  refine ⟨fun G _ => G = F,fun G t _ hG => .of_forall fun _ => hG,fun t _ => ?_,?_⟩
  · filter_upwards [eventually_off P t] with z hz
    exact ⟨F,rfl,(P.finite_toSet.isClosed.isOpen_compl.eventually_mem hz).mono fun u hu => hf u hu⟩
  rintro t _ G H rfl rfl _ _
  exact ⟨0,by simp⟩

end
end ZilberPink.Fuchsian.Infinitesimal
