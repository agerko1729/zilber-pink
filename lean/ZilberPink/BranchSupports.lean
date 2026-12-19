import ZilberPink.BranchMap
import ZilberPink.LocalBranchEquations

/-! # Comparing the image germs of two branches with the same central value -/

namespace ZilberPink.Coordinates.DomainQuotient

open ComplexGerms.LocalBranch Set Filter Function
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n d r k l p e : ℕ}
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y d}
    {u v : DomainQuotient Γ D} {x : X} {y : Y}

namespace BranchMap

variable (P : BranchMap M Γ D p) (S : BranchMap N Γ D p)

/-- Every ambient holomorphic equation of the first branch holds on the second. -/
def Supports (x : X) (y : Y) : Prop :=
  ∀ (j : ℕ) (f g : DomainQuotient Γ D → Vec j), Holomorphic univ (P.val x) f → Holomorphic univ (P.val x) g →
    M.Near x (fun t => f (P.val t) = g (P.val t)) → N.Near y (fun t => f (S.val t) = g (S.val t))

theorem supports_iff (A : M.LocalPlot univ x e) (hc : P.val x = S.val y)
    (L : EmbeddingChart u k) (hx : P.val x ∈ L.region)
    {q : Vec k → Vec p} {ψ : Vec p → Vec k}
    (hq : AnalyticAt ℂ q (P.coord L x)) (hψ : AnalyticAt ℂ ψ (q (P.coord L x)))
    (he : M.Near x (fun t => P.coord L t = ψ (q (P.coord L t)))) :
    P.Supports S x y ↔ N.Near y (fun t => S.coord L t = ψ (q (S.coord L t))) := by
  have hl := L.holomorphic _ hx
  refine ⟨fun h => h _ _ _ hl (hl.comp (mem_univ _) (hψ.comp hq)) he,fun hy j f g hf hg hfg => ?_⟩
  obtain ⟨a,ha,ha'⟩ := L.factor_vec hx hf
  obtain ⟨b,hb,hb'⟩ := L.factor_vec hx hg
  have hh : M.Near x (fun t => a (P.coord L t) = b (P.coord L t)) :=
    (hfg.and (P.near (ha'.and hb'))).mono fun _ h => (h.2.1.trans h.1).trans h.2.2.symm
  let C := P.coord L ∘ A.g
  have hC : AnalyticAt ℂ C 0 := (A.center.symm ▸ P.germ L hx).plot A.plot
  have h₀ : C 0 = P.coord L x := congrArg (P.coord L) A.center
  have hfull : Full p C 0 := P.full L hx A
  rw [← A.center] at he hh
  have he' := A.plot.eventually_of_near he
  have hh' := A.plot.eventually_of_near hh
  have hsame := hfull.identifies hC (h₀.symm ▸ hq) (h₀.symm ▸ hψ) he' (h₀.symm ▸ ha) (h₀.symm ▸ hb) hh'
  rw [h₀] at hsame
  have ht := (L.continuous _ hx).eventually (hq.continuousAt.eventually hsame)
  rw [hc] at ht ha' hb'
  refine (hy.and (S.near ((ha'.and hb').and ht))).mono fun t h => ?_
  have heq : a (S.coord L t) = b (S.coord L t) := by rw [h.1]; exact h.2.2
  exact (h.2.1.1.symm.trans heq).trans h.2.1.2

end BranchMap
end ZilberPink.Coordinates.DomainQuotient
