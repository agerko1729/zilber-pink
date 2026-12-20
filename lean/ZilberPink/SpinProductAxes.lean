import ZilberPink.SpinProductIdeal
import ZilberPink.AffinePowerMonodromy
import ZilberPink.TransvectionBlock

/-! Independent monodromy directions on the two factors of a product base. -/

namespace ZilberPink.Fuchsian.SpinSquare.Product

open Dimension Matrix Module Coordinates Set Function
noncomputable section

open HodgeSum Transvection

variable {A B : ModelObj} {r s : ℕ} {V : Variation A.M r} {W : Variation B.M s}
    {hw : W.weight = V.weight} {u : (A.product B).X}
    (D : V.MonodromySplit A.smooth u.fst) (E : W.MonodromySplit B.smooth u.snd)
    (K : (V.productSum W hw).MonodromySplit (A.product B).smooth u)

theorem assemble {X : Mat s} {Y : Mat r} (hx : X ∈ E.movingLie ℂ) (hy : Y ∈ D.movingLie ℂ) :
    block X Y ∈ K.movingLie ℂ := by
  rw [E.movingLie_complex] at hx
  rw [D.movingLie_complex] at hy
  rw [K.movingLie_complex]
  exact V.block_mem_productSum_lie W hw u hy hx

theorem decompose {T : Mat (s+r)} (hT : T ∈ K.movingLie ℂ) :
    ∃ X ∈ E.movingLie ℂ, ∃ Y ∈ D.movingLie ℂ, T = block X Y := by
  rw [K.movingLie_complex] at hT
  rw [D.movingLie_complex,E.movingLie_complex]
  obtain ⟨ha,hb,he⟩ := V.productSum_lie W hw u hT
  exact ⟨_,ha,_,hb,he⟩

def leftAxis : Axis (B:=A.product B) E K where
  l := (blocks s r).comp (LinearMap.inl ℂ (Mat s) (Mat r))
  inj X Y h := congrArg Prod.fst (injective_blocks h)
  br X Y := by
    change block (X*Y-Y*X) (0 : Mat r) = block X (0 : Mat r) * block Y (0 : Mat r) -
      block Y (0 : Mat r) * block X (0 : Mat r)
    rw [block_mul,block_mul,block_sub,sub_self]
  rational σ X := by
    change block (X.map σ.toRingHom) (0 : Mat r) = (block X (0 : Mat r)).map σ.toRingHom
    rw [block_map,Matrix.map_zero _ (map_zero _)]
  mem X hX := assemble D E K hX (D.movingLie ℂ).zero_mem
  action Y hY := by
    obtain ⟨X,hX,Z,hZ,rfl⟩ := decompose D E K hY
    refine ⟨X,hX,fun T => ?_⟩
    change block X Z * block T (0 : Mat r) - block T (0 : Mat r) * block X Z =
      block (X * T - T * X) (0 : Mat r)
    rw [block_mul,block_mul,block_sub,mul_zero,zero_mul,sub_self]

def rightAxis : Axis (B:=A.product B) D K where
  l := (blocks s r).comp (LinearMap.inr ℂ (Mat s) (Mat r))
  inj X Y h := congrArg Prod.snd (injective_blocks h)
  br X Y := by
    change block (0 : Mat s) (X*Y-Y*X) = block (0 : Mat s) X * block (0 : Mat s) Y -
      block (0 : Mat s) Y * block (0 : Mat s) X
    rw [block_mul,block_mul,block_sub,sub_self]
  rational σ X := by
    change block (0 : Mat s) (X.map σ.toRingHom) = (block (0 : Mat s) X).map σ.toRingHom
    rw [block_map,Matrix.map_zero _ (map_zero _)]
  mem X hX := assemble D E K (E.movingLie ℂ).zero_mem hX
  action Y hY := by
    obtain ⟨X,hX,Z,hZ,rfl⟩ := decompose D E K hY
    refine ⟨Z,hZ,fun T => ?_⟩
    change block X Z * block (0 : Mat s) T - block (0 : Mat s) T * block X Z =
      block (0 : Mat s) (Z * T - T * Z)
    rw [block_mul,block_mul,block_sub,mul_zero,zero_mul,sub_self]

theorem axes_span : (leftAxis D E K).push ⊤ ⊔ (rightAxis D E K).push ⊤ = ⊤ := by
  apply top_unique
  intro T _
  obtain ⟨X,hX,Y,hY,he⟩ := decompose D E K T.property
  let F := leftAxis D E K
  let G := rightAxis D E K
  let a : E.movingLie ℂ := ⟨X,hX⟩
  let b : D.movingLie ℂ := ⟨Y,hY⟩
  have hh : T = F.hom a + G.hom b := by
    apply Subtype.ext
    change T.val = (blocks s r) (X,0) + (blocks s r) (0,Y)
    rw [←map_add,show (X,0) + (0,Y) = (X,Y) by simp,he]
    rfl
  let S := F.push ⊤ ⊔ G.push ⊤
  rw [hh]
  exact S.add_mem ((show F.push ⊤ ≤ S from le_sup_left) ⟨a,trivial,rfl⟩)
    ((show G.push ⊤ ≤ S from le_sup_right) ⟨b,trivial,rfl⟩)

end
end ZilberPink.Fuchsian.SpinSquare.Product
