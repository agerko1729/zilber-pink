import ZilberPink.MultisectionSpan
import ZilberPink.MultisectionProjection
import ZilberPink.MMBracket

/-!
# Conjugation on the power span

In the integral subsystem obtained from this span,
the elements in the kernel of the projection act trivially.
The projected power span contains the source monodromy Lie algebra.
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

variable {A B : ModelObj} {r s k : ℕ} {V : Variation A.M r} {W : Variation B.M s}
    {z : A.X} {w : B.X}

theorem Variation.Subsystem.basis_pi {E : IntegralEmbedding (r*r) k}
    (D : (V.based A.smooth z).endomorphisms.Subsystem E) (g : A.M.Loops z) (v : Vec k) :
    E.basisMap ((D.variation.piMatrices (A.M.point z) g).mulVec v) =
      V.piMatrices (A.M.point z) g * E.basisMap v * V.piMatrices (A.M.point z) g⁻¹ := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  change E.basisMap ((D.variation.transportChange γ).l.mulVec v) =
    (V.transportChange γ).l * E.basisMap v * (V.transportChange γ.symm).l
  rw [E.basisMap_apply,D.end_transport,V.based_loop,V.transportChange_symm,RationalChange.inv_l]
  rfl

namespace PowerProjection

variable {G : Type} [Group G] {i : A.M.Loops z →* G} {j : B.M.Loops w →* G}
    (Q : PowerProjection i j (V.piMatrices (A.M.point z)) (W.piMatrices (B.M.point w)))

theorem lie_le_map (hj : Surjective j) :
    lieSpace (V.rational_algebraicMonodromy z) ≤ (W.powerSpan w Q.d).map Q.P := by
  apply (V.lie_le_powerSpan z Q.d Q.pos).trans
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  obtain ⟨l,hl⟩ := hj (i g)
  exact ⟨_,W.power_mem w Q.d l,Q.powers g l hl.symm⟩

theorem commutes {g : A.M.Loops z} {l : B.M.Loops w} (he : i g = j l) {T : Mat s}
    (ht : T ∈ W.powerSpan w Q.d) :
    Q.P (W.piMatrices (B.M.point w) l * T * W.piMatrices (B.M.point w) l⁻¹) =
      V.piMatrices (A.M.point z) g * Q.P T * V.piMatrices (A.M.point z) g⁻¹ := by
  induction ht using Submodule.span_induction with
  | mem T ht =>
    obtain ⟨t,rfl⟩ := ht
    simpa only [map_mul] using Q.conj g l t he
  | zero => simp
  | add X Y _ _ hx hy => simp only [mul_add,add_mul,map_add,hx,hy]
  | smul c X _ hx => simp only [mul_smul_comm,smul_mul_assoc,map_smul,hx]

theorem fixed_of_kernel {l : B.M.Loops w} (hl : j l = 1) {T : Mat s} (ht : T ∈ W.powerSpan w Q.d) :
    W.piMatrices (B.M.point w) l * T * W.piMatrices (B.M.point w) l⁻¹ = T := by
  induction ht using Submodule.span_induction with
  | mem T ht =>
    obtain ⟨t,rfl⟩ := ht
    simpa only [map_mul] using Q.descends l t hl
  | zero => simp
  | add X Y _ _ hx hy => simp only [mul_add,add_mul,hx,hy]
  | smul c X _ hx => simp only [mul_smul_comm,smul_mul_assoc,hx]

theorem kills_kernel {E : IntegralEmbedding (s*s) k} (D : (W.based B.smooth w).endomorphisms.Subsystem E)
    (hE : E.space = EndHodge.subspace (W.powerSpan w Q.d)) (l : B.M.Loops w) (hl : j l = 1) :
    D.variation.piMatrices (B.M.point w) l = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [Matrix.one_mulVec]
  apply E.basisMap_injective
  rw [D.basis_pi]
  exact Q.fixed_of_kernel hl (IntegralEmbedding.basisMap_mem hE v)

end PowerProjection
end
end ZilberPink.Coordinates
