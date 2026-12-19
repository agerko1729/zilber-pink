import ZilberPink.MixedCuspIndependent
import ZilberPink.MixedCuspMorphism

/-! # Projections to arbitrary collections of Deligne summands -/

namespace ZilberPink.MixedFiltrations

open Set

variable {K E V : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup V] [Module K V]
    (D : MixedFiltrations K E) {A : Set (ℤ × ℤ)} {j p : ℤ} {x : E}

noncomputable def cut (A : Set (ℤ × ℤ)) : E →ₗ[K] E :=
  (D.part A).projection (D.part Aᶜ) (D.complementary A)

theorem cut_mem (A : Set (ℤ × ℤ)) (x : E) : D.cut A x ∈ D.part A :=
  Submodule.projection_apply_mem (D.complementary A) x

theorem cut_id (hx : x ∈ D.part A) : D.cut A x = x :=
  Submodule.projection_apply_left (D.complementary A) ⟨x,hx⟩

theorem cut_zero (hx : x ∈ D.part Aᶜ) : D.cut A x = 0 :=
  Submodule.projection_apply_of_mem_right (D.complementary A) hx

theorem cut_piece (hx : x ∈ D.piece j p) (h : (j,p) ∈ A) : D.cut A x = x :=
  D.cut_id (D.cell_le_part h hx)

theorem cut_piece_zero (hx : x ∈ D.piece j p) (h : (j,p) ∉ A) : D.cut A x = 0 :=
  D.cut_zero (D.cell_le_part (A := Aᶜ) h hx)

theorem ext_piece {f g : E →ₗ[K] V} (h : ∀ j p x, x ∈ D.piece j p → f x = g x) : f = g := by
  have he : (f-g).ker = ⊤ := D.generated fun j p x hx => sub_eq_zero.mpr (h j p x hx)
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp he)

theorem cut_inter (A B : Set (ℤ × ℤ)) : (D.cut A).comp (D.cut B) = D.cut (A ∩ B) := by
  apply D.ext_piece
  intro j p x hx
  rw [LinearMap.comp_apply]
  by_cases hb : (j,p) ∈ B
  · rw [D.cut_piece hx hb]
    by_cases ha : (j,p) ∈ A
    · rw [D.cut_piece hx ha,D.cut_piece hx (A := A ∩ B) ⟨ha,hb⟩]
    rw [D.cut_piece_zero hx ha,D.cut_piece_zero hx (A := A ∩ B) (fun h => ha h.1)]
  rw [D.cut_piece_zero hx hb,map_zero,D.cut_piece_zero hx (A := A ∩ B) (fun h => hb h.2)]

variable {D} {B : MixedFiltrations K V} {f : E →ₗ[K] V} {d e : ℤ}

theorem Morphism.cut (h : Morphism D B f d e) {U S : Set (ℤ × ℤ)}
    (he : ∀ j p, (j,p) ∈ U ↔ (j+d,p+e) ∈ S) : f.comp (D.cut U) = (B.cut S).comp f := by
  apply D.ext_piece
  intro j p x hx
  simp only [LinearMap.comp_apply]
  by_cases hu : (j,p) ∈ U
  · rw [D.cut_piece hx hu,B.cut_piece (h.piece _ _ hx) ((he _ _).mp hu)]
  rw [D.cut_piece_zero hx hu,map_zero,B.cut_piece_zero (h.piece _ _ hx) (mt (he _ _).mpr hu)]

end ZilberPink.MixedFiltrations
