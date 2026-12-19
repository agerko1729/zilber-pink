import ZilberPink.OrbitComponentEquations
import ZilberPink.AnalyticGraph

/-!
# Local holomorphic equations of an arithmetic open
-/

namespace ZilberPink.SheetReturns

open Coordinates Set Filter Separation Precision.DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q : ℕ} {π : Fin n → Fin q} {b : ℕ}
open MvPolynomial ComplexGerms

theorem ArithmeticPiece.zerosAt {E : CoeffField} {S : Set (Vec q)} {x : Vec q}
    (h : ArithmeticPiece E S) (hx : x ∈ S) : ZerosAt S x := by
  classical
  obtain ⟨I,U,hS⟩ := h
  obtain ⟨g,hg,hg'⟩ := (hS ▸ hx).2
  let v := fun (p : Affine.Poly E q) (y : Vec q) => eval₂ (algebraMap E ℂ) y p
  have ha (p) : AnalyticAt ℂ (v p) x := by
    simp only [v,← eval_map]
    exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _
  obtain ⟨t,ht⟩ := IsNoetherian.noetherian (Ideal.span I)
  refine ⟨t.image v,fun _ hf => ?_,?_⟩
  · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hf
    exact ha p
  filter_upwards [(ha g).continuousAt.eventually_ne hg'] with y hy
  have he : (∀ p ∈ I, v p y = 0) ↔ ∀ p ∈ t, v p y = 0 := by
    let J := RingHom.ker (eval₂Hom (algebraMap E ℂ) y)
    change I ⊆ (J : Set (Affine.Poly E q)) ↔ (t : Set (Affine.Poly E q)) ⊆ (J : Set (Affine.Poly E q))
    rw [← Ideal.span_le,← Ideal.span_le]
    exact iff_of_eq (congrArg (fun K => K ≤ J) ht.symm)
  rw [Finset.forall_mem_image,← he,hS]
  exact ⟨And.left,fun h => ⟨h,g,hg,hy⟩⟩

theorem analyticAt_of_graph {f : Vec n → Vec q} {x : Vec n}
    (h : ContinuousAt f x) (hz : ZerosAt {t : Vec n × Vec q | f t.1 = t.2} (x,f x)) :
    AnalyticAt ℂ f x := by
  have hi : InjOn Prod.fst {t : Vec n × Vec q | f t.1 = t.2} :=
    fun _ hu _ hv he => Prod.ext he (hu.symm.trans ((congrArg f he).trans hv))
  obtain ⟨g,hg,_,he⟩ := exists_analytic_graph hz rfl hi (fun T _ ht =>
    ((continuousAt_id.prodMk h).eventually ht).mono (fun _ h => h rfl))
  exact hg.congr (he.mono (fun _ h => h.symm))

end
end ZilberPink.SheetReturns
