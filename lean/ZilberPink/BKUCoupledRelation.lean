import ZilberPink.BKUCoupledProjection

/-!
# Rectangular comparison along a subdirect sum

After fixing complements of the two axes, projecting either
coordinate of the relation determines that projection uniquely
from the other coordinate.
-/

namespace ZilberPink.Coordinates.CoupledLie

open Set Function Matrix
noncomputable section

variable {m n : ℕ}

abbrev Relations (m n : ℕ) := Submodule ℂ (Vec m × Vec n)
def axis (K : Relations m n) := K.comap (LinearMap.inr ℂ (Vec m) (Vec n))
def flip (K : Relations m n) := K.comap (LinearEquiv.prodComm ℂ (Vec n) (Vec m)).toLinearMap

variable {K : Relations m n} {A : Complement (axis (flip K))} {B : Complement (axis K)}
    {L : Matrix (Fin n) (Fin m) ℂ} {R : Matrix (Fin m) (Fin n) ℂ}

def Presents (K : Relations m n) (B : Complement (axis K)) (L : Matrix (Fin n) (Fin m) ℂ) : Prop :=
  ∀ x y, (x,y) ∈ K → L.mulVec x = B.val.mulVec y

theorem exists_map (B : Complement (axis K)) (h : ∀ x, ∃ y, (x,y) ∈ K) :
    ∃ L, Presents K B L := by
  choose f hf using h
  have he (x y) (hxy : (x,y) ∈ K) : B.val.mulVec (f x) = B.val.mulVec y := by
    have hh : (x - x, f x - y) ∈ K := K.sub_mem (hf x) hxy
    rw [sub_self] at hh
    exact sub_eq_zero.mp (by rw [←mulVec_sub];exact B.kills _ hh)
  let p : Vec m →ₗ[ℂ] Vec n :=
    { toFun := fun x => B.val.mulVec (f x)
      map_add' := fun x y => (he (x+y) (f x + f y) (K.add_mem (hf x) (hf y))).trans (mulVec_add _ _ _)
      map_smul' := fun c x => (he (c • x) (c • f x) (K.smul_mem c (hf x))).trans (mulVec_smul _ _ _) }
  exact ⟨LinearMap.toMatrix' p,fun x y hxy => (LinearMap.toMatrix'_mulVec _ _).trans (he x y hxy)⟩

theorem Presents.comp (h : Presents K B L) (hr : Presents (flip K) A R)
    (hs : ∀ y, ∃ x, (x,y) ∈ K) : L*R = B.val := by
  apply Matrix.ext_iff_mulVec.mpr
  intro y
  obtain ⟨x,hx⟩ := hs y
  rw [←mulVec_mulVec,hr y x hx]
  have hu : (x-A.val.mulVec x,(0:Vec n)) ∈ K := A.diff x
  have hv : (x-(x-A.val.mulVec x),y-0) ∈ K := K.sub_mem hx hu
  rw [sub_sub_cancel,sub_zero] at hv
  exact h _ _ hv

theorem Presents.intertwines (h : Presents K B L) (hs : ∀ x, ∃ y, (x,y) ∈ K)
    {X : Mat m} {Y : Mat n} (hc : Commute B.val Y)
    (ht : ∀ x y, (x,y) ∈ K → (X.mulVec x,Y.mulVec y) ∈ K) : L*X = Y*L := by
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨y,hy⟩ := hs x
  rw [←mulVec_mulVec,←mulVec_mulVec,h _ _ (ht _ _ hy),h _ _ hy,mulVec_mulVec,mulVec_mulVec,hc.eq]

end
end ZilberPink.Coordinates.CoupledLie
