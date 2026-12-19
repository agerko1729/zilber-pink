import ZilberPink.GramVolumeCost
import ZilberPink.GramVolumeDual
import ZilberPink.GramFieldDeck
import ZilberPink.GramVolumeShortWord

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix Energy.Hermitian GramField GramLeak GramVolume RiemannCover PathCover
open scoped ComplexOrder MatrixOrder
variable {r : ℕ} (X : Frame (Fin r))

def dual : Frame (Fin r) where
  val := (X⁻¹).valᴴ
  inv := X.valᴴ
  val_inv := by rw [← conjTranspose_mul,Units.mul_inv,conjTranspose_one]
  inv_val := by rw [← conjTranspose_mul,Units.inv_mul,conjTranspose_one]

theorem gram_dual : gram (dual X) = metric X := by
  change (X⁻¹).valᴴ * (X⁻¹).valᴴᴴ = _
  rw [conjTranspose_conjTranspose]
  rfl

theorem metric_dual : metric (dual X) = gram X := by
  change X.valᴴᴴ * X.valᴴ = _
  rw [conjTranspose_conjTranspose]
  rfl

private theorem cancel : metric X * gram X = 1 := by
  unfold metric gram
  rw [mul_assoc,← mul_assoc (X⁻¹).val,Units.inv_mul,one_mul,← conjTranspose_mul,Units.mul_inv,conjTranspose_one]

theorem parallel_dual {G : Type} [Group G] {ρ : G →* Equiv.Perm (Fin r)}
    (h : Parallel ρ X) : Parallel ρ (dual X) := by
  have ht : gram X * metric X = 1 := by simpa only [gram_dual,metric_dual] using cancel (dual X)
  intro g
  let A := (ρ g)⁻¹.permMatrix ℂ
  change A*gram (dual X) = gram (dual X)*A
  rw [gram_dual]
  have hc : A*gram X = gram X*A := (h g).eq
  calc
    _ = metric X * (gram X * A) * metric X := by rw [← mul_assoc,cancel,one_mul]
    _ = _ := by rw [← hc,mul_assoc,mul_assoc,ht,mul_one]

private theorem into_dual (Y : Frame (Fin r)) : leak 1 (dual Y) X = leak 1 (dual X) Y := by
  rw [leak_metric,leak_gram]
  simp only [conjTranspose_one,mul_one,one_mul,metric_dual,gram_dual,logdet,sub_div,add_comm]

variable {P : Finset ℂ} {w : punctured P} {n : ℕ} {M : Model P n} [ConnectedSpace M.Ω]
    {G : Type} [Group G] [Fintype G] (D : ArithmeticFrame.Deck M G)
    (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ))

/-- Use the sum of the precision matrices, one per sheet, to
obtain an invariant register norm. -/
theorem exists_precision [Fintype (M.layer w)] (x : M.layer w) (hX : H.value x.val = metric X) :
    ∃ Z, Parallel ρ Z ∧ metric Z = (∑ i : M.layer w, H.value i.val) ∧ leak 1 Z X ≤ r*Real.log 2/2 := by
  classical
  obtain ⟨Z,hZ,hb,he⟩ := exists_anchor ρ (dual X)
  refine ⟨dual Z,parallel_dual Z hZ,?_,?_⟩
  · let f : G → M.layer w := fun g => ⟨D.act g x.val,((D.arrow g).proj x.val).trans x.property⟩
    have hi : Injective f := by
      intro a b h
      have h' : (D.arrow a).map x.val = (D.arrow b).map x.val := congrArg Subtype.val h
      have hk : (D.arrow (a⁻¹*b)).map x.val = x.val := by rw [D.mul,← h',← D.mul,inv_mul_cancel,D.one]
      exact inv_mul_eq_one.mp (D.free _ _ hk)
    have hs : Surjective f := by
      intro y
      obtain ⟨g,hg⟩ := D.transitive x.val y.val (x.property.trans y.property.symm)
      exact ⟨g,Subtype.ext hg⟩
    rw [metric_dual,he,← Equiv.sum_comp (Equiv.ofBijective f ⟨hi,hs⟩)]
    refine Finset.sum_congr rfl fun g _ => ?_
    have ha : (flat D).deck g⁻¹ x.val = D.act g x.val := by change D.act (g⁻¹)⁻¹ _ = _;rw [inv_inv]
    change translate ρ (dual X) g = H.value (D.act g x.val)
    rw [← ha,H.equivariant,hX,translate,gram_dual]
    change _ = ((ρ (g⁻¹))⁻¹.permMatrix ℂ)ᴴ * metric X * (ρ (g⁻¹))⁻¹.permMatrix ℂ
    simp
  · rw [into_dual]
    simpa using leak_to_larger hb

end
end ZilberPink.GramRadius
