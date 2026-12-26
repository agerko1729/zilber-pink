import ZilberPink.Spectrum.Products.Factor

/-!
# Adding a common spectator preserves relative laws

The spectator may vary with the inner index. The dimension
scale is multiplied by its number of rows, while the unit
used for shifts and metric distances stays the same. No
uniform bound on its dimension or volume is required.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter
noncomputable section
variable {α : Type*} {l : Filter α} (M : Scales l) (G : ∀ i, Factor (M.P i))
    (V : α → Type) [∀ i, Fintype (V i)]

def Scales.withFactor : Scales l where
  P i := (G i).data
  s i := M.s i * Fintype.card (G i).W
  pos i := mul_pos (M.pos i) (by positivity)
  B := M.B
  large := M.large
  sizes := M.sizes

theorem Scales.withFactor_dim {R : ℝ} (hs : ∀ i, M.s i = Fintype.card (V i)*R) (i : α) :
    (M.withFactor G).s i = Fintype.card (V i × (G i).W)*R := by
  simp only [withFactor,Fintype.card_prod,Nat.cast_mul,hs]
  ring

namespace Family
variable {M V} (A B : Family M V)
local notation "N" => M.withFactor G
local notation "Y" => fun i => V i × Factor.W (G i)
local notation "C" => M.calculus V
local notation "D" => Scales.calculus N Y

def withFactor : Family N Y where
  sys i := (G i).lift (A.sys i)
  size := by
    obtain ⟨c,k,h⟩ := A.size
    refine ⟨c,k,h.mono fun i hi => ⟨hi.1,?_⟩⟩
    change (((G i).data.dimension ((G i).lift (A.sys i))) : ℝ) ≤ c*(M.s i * Fintype.card (G i).W)
    unfold Factor.data Factor.lift
    rw [Data.liftTensor_dimension,Nat.cast_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hi.2 (Nat.cast_nonneg _)

theorem factor_shift (r : ℝ) : (A.shift r).withFactor G = (A.withFactor G).shift r :=
  Family.ext _ _ (funext fun i => (M.P i).liftTensor_scale _ _ _ _ _)

theorem factor_gap : (D).gap (A.withFactor G) (B.withFactor G) = (C).gap A B := by
  change ((A.withFactor G).join (B.withFactor G)).value - (B.withFactor G).value =
    (A.join B).value - B.value
  unfold value
  rw [← map_sub,← map_sub]
  exact congrArg (Asymptotic.mk l) (funext fun i => (G i).normalized_gain (A.sys i) (B.sys i) (M.s i))

def factorMap : (C).Space →o (D).Space := (C).lift (D) (fun A => A.withFactor G)
  (fun {A B} h => ((D).le_iff_gap _ _).mpr ((factor_gap G A B).trans (((C).le_iff_gap _ _).mp h)))

@[simp] theorem factorMap_point : factorMap G ((C).point A) = (D).point (A.withFactor G) := rfl

end Family

namespace Scales
variable {L : Ultrafilter α} (P : Scales (L : Filter α)) (K : ∀ i, Factor (P.P i))
    {R : ℝ} (hr : 0 < R) (hs : ∀ i, P.s i = Fintype.card (V i)*R)
local notation "T" => P.shifted V hr hs
local notation "S" => Scales.shifted (fun i => V i × Factor.W (K i)) (P.withFactor K) hr (P.withFactor_dim K V hs)

/-- Tensor every variable by the same generator and the linear
equations and output maps by the identity on its rows. -/
def tensor : (T).CallMap S where
  map := Family.factorMap K
  call x z r := by
    obtain ⟨A,rfl⟩ := (P.calculus V).point_surjective x
    obtain ⟨B,rfl⟩ := (P.calculus V).point_surjective z
    simp only [Family.factorMap_point,call_point,← Family.factor_shift,Family.factor_gap]

/-- Both segments have the same added generator at every inner index. -/
theorem tensor_midpoints {O : (P.calculus V).Space} (A B : (T).Ends O) :
    dist ((P.tensor V K hr hs).ends A).center ((P.tensor V K hr hs).ends B).center =
      dist A.center B.center :=
  (P.tensor V K hr hs).dist_center A B

end Scales
end
end ZilberPink.Spectrum.Presentation

/-!
## Shifted gains determine the lattice operations
-/

namespace ZilberPink.Spectrum.Presentation.Shifted
noncomputable section
variable {α X Y : Type*} {L : Ultrafilter α} [Lattice X] [Lattice Y]
    {T : Shifted L X} {S : Shifted L Y} (F : T.CallMap S) (h : StrictMono S.v)

include h in
private theorem same {x y : Y} (hle : x ≤ y) (he : S.v x = S.v y) : x = y := by
  by_contra hn
  exact (h (lt_of_le_of_ne hle hn)).ne he

include h in
theorem gain_zero {x y : Y} : S.gain x y = 0 ↔ y ≤ x := by
  rw [gain,sub_eq_zero]
  constructor
  · intro he
    exact le_sup_right.trans (same h le_sup_left he.symm).ge
  intro hy
  rw [sup_of_le_left hy]

namespace CallMap
theorem map_gain (x y : X) : S.gain (F.map x) (F.map y) = T.gain x y := by
  simpa only [call_zero] using F.call x y 0

include h

theorem mono : Monotone F.map := by
  intro x y hxy
  apply (gain_zero h).mp
  rw [map_gain,gain,sup_of_le_left hxy,sub_self]

theorem map_sup (x y : X) : F.map (x ⊔ y) = F.map x ⊔ F.map y := by
  have a := F.mono h (le_sup_left : x ≤ x ⊔ y)
  have b := F.mono h (le_sup_right : y ≤ x ⊔ y)
  have he : S.gain (F.map x) (F.map y) = S.gain (F.map x) (F.map (x ⊔ y)) := by
    rw [map_gain,map_gain,gain,gain,sup_of_le_right le_sup_left]
  rw [gain,gain,sup_of_le_right a,sub_left_inj] at he
  exact (same h (sup_le a b) he).symm

theorem map_inf (x y : X) : F.map (x ⊓ y) = F.map x ⊓ F.map y := by
  have a := F.mono h (inf_le_left : x ⊓ y ≤ x)
  have b := F.mono h (inf_le_right : x ⊓ y ≤ y)
  have he : S.gain (F.map (x ⊓ y)) (F.map y) = S.gain (F.map x) (F.map y) := by
    rw [map_gain,map_gain,gain_meet,gain_meet,inf_of_le_left inf_le_right]
  rw [gain_meet,gain_meet,inf_of_le_left b,sub_right_inj] at he
  exact same h (le_inf a b) he

theorem map_sh (r : ℝ) (x : X) : F.map (T.sh r x) = S.sh r (F.map x) := by
  apply le_antisymm
  · apply (gain_zero h).mp
    change S.call (F.map x) (F.map (T.sh r x)) r = 0
    rw [F.call,Shifted.call,gain,sup_idem,sub_self]
  apply (gain_zero h).mp
  have he := F.call (T.sh r x) x (-r)
  rw [call_neg,call_neg,neg_neg] at he
  rw [he,gain,sup_idem,sub_self]

end CallMap
end
end ZilberPink.Spectrum.Presentation.Shifted
