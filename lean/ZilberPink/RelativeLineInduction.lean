import ZilberPink.AOStabilizer
import ZilberPink.RestrictedCharacters
import ZilberPink.MNMonodromy
import ZilberPink.InducedMatrix

/-!
# Finitely many extensions of finitely many restricted characters

With a semisimple restriction to a subgroup of finite index,
equal restricted characters give intertwiners. Every extension
embeds in the same induced representation, so only finitely
many characters can occur.
-/

namespace ZilberPink.Coordinates

open Set Function Arithmetic DirectImage
noncomputable section

variable {G H : Type} [Group G] [Group H] {r : ℕ}

theorem CosetFrames.induce_embedding {U : Subgroup G} (F : CosetFrames U) (ρ : U →* Mat r) (σ : G →* Mat r)
    (X : Mat r) (hi : Injective X.mulVec) (he : ∀ g : U, ρ g * X = X * σ g.val) :
    ∃ J : Matrix (Fin (F.q*r)) (Fin r) ℂ, Injective J.mulVec ∧ ∀ g, F.induce ρ g * J = J * σ g := by
  let M (i) := X * σ (F.rep i)⁻¹
  let J : Matrix (Fin (F.q*r)) (Fin r) ℂ := join (fun i => M i)
  have hJ (v : Vec r) (i : Fin F.q) : slot (J.mulVec v) i = (M i).mulVec v := by
    funext j
    simp only [slot,Matrix.mulVec,J,join_index]
  have hm (g : G) (i : Fin F.q) : ρ (F.entry g i) * M (F.perm g i) = M i * σ g := by
    have hh : (F.entry g i).val * (F.rep (F.perm g i))⁻¹ = (F.rep i)⁻¹ * g := by
      apply mul_left_cancel (a := F.rep i)
      rw [← mul_assoc,F.entry_spec,mul_inv_cancel_right,mul_inv_cancel_left]
    unfold M
    rw [← mul_assoc,he,mul_assoc,← map_mul,hh,map_mul,← mul_assoc]
  refine ⟨J,fun v w hv => hi ?_,fun g => Matrix.ext_iff_mulVec.mpr fun v => slot_ext fun i => ?_⟩
  · have h := congrArg (fun u => slot u F.ref) hv
    simpa only [hJ,M,F.identity,inv_one,map_one,mul_one] using h
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  change slot ((blocks (F.perm g) (fun t => ρ (F.entry g t))).mulVec (J.mulVec v)) i = _
  rw [slot_blocks,hJ,hJ,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hm]

private theorem conjugator {ρ σ : H →* Mat r}
    (hr : (matrixRep ρ).IsSemisimpleRepresentation) (hs : (matrixRep σ).IsSemisimpleRepresentation)
    (ht : matrixTrace ρ = matrixTrace σ) :
    ∃ X : Mat r, Injective X.mulVec ∧ ∀ g, ρ g * X = X * σ g := by
  letI := hr
  letI := hs
  obtain ⟨e,he⟩ := exists_intertwiner_of_trace (matrixRep σ) (matrixRep ρ)
    (fun g => (Matrix.trace_toLin'_eq _).trans ((congrFun ht.symm g).trans (Matrix.trace_toLin'_eq _).symm))
  let X := LinearMap.toMatrix' e.toLinearMap
  have hx (v : Vec r) : X.mulVec v = e v := LinearMap.toMatrix'_mulVec _ v
  refine ⟨X,fun _ _ h => e.injective (by simpa only [hx] using h),fun g => Matrix.ext_iff_mulVec.mpr fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hx,hx]
  exact (he g v).symm

theorem finite_extended_characters {T : Type} (f : H →* G) (hi : f.range.FiniteIndex)
    (σ : T → G →* Mat r) (hs : ∀ a, (matrixRep ((σ a).comp f)).IsSemisimpleRepresentation)
    (ht : (range fun a => matrixTrace ((σ a).comp f)).Finite) : (range fun a => matrixTrace (σ a)).Finite := by
  letI := hi
  obtain ⟨F⟩ := exists_cosetFrames f.range
  let U := fun χ => {a | matrixTrace ((σ a).comp f) = χ}
  have hu (χ) (hχ : χ ∈ range fun a => matrixTrace ((σ a).comp f)) :
      (range fun a : U χ => matrixTrace (σ a.val)).Finite := by
    obtain ⟨b,hb⟩ := hχ
    let ρ := (σ b).comp f.range.subtype
    have hm (a : U χ) : ∃ J : Matrix (Fin (F.q*r)) (Fin r) ℂ,
        Injective J.mulVec ∧ ∀ g, F.induce ρ g * J = J * σ a.val g := by
      obtain ⟨X,hX,he⟩ := conjugator (hs b) (hs a.val) (hb.trans a.property.symm)
      refine F.induce_embedding ρ (σ a.val) X hX ?_
      rintro ⟨_,g,rfl⟩
      exact he g
    choose J hJ he using hm
    exact finite_restricted_characters (F.induce ρ) (fun a : U χ => σ a.val) J hJ he
  refine (ht.biUnion hu).subset ?_
  rintro _ ⟨a,rfl⟩
  exact mem_iUnion₂.mpr ⟨_,mem_range_self a,⟨a,rfl⟩,rfl⟩

end
end ZilberPink.Coordinates
