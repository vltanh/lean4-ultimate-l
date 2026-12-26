module

public meta import Lean.Elab.Command
import all UltimateL.Basic.Determinacy.AdmissibleNorm
import all UltimateL.Basic.Determinacy.AxiomOfDeterminacy
import all UltimateL.Basic.Determinacy.BranchContradiction
import all UltimateL.Basic.Determinacy.BranchStages
import all UltimateL.Basic.Determinacy.CodedModels
import all UltimateL.Basic.Determinacy.CodingComplexity
import all UltimateL.Basic.Determinacy.CodingLemma
import all UltimateL.Basic.Determinacy.CodingStep
import all UltimateL.Basic.Determinacy.CofinalEmbeddings
import all UltimateL.Basic.Determinacy.ConeMeasure
import all UltimateL.Basic.Determinacy.Cones
import all UltimateL.Basic.Determinacy.Construction
import all UltimateL.Basic.Determinacy.ContinuouslyIllfounded
import all UltimateL.Basic.Determinacy.CopyMaps
import all UltimateL.Basic.Determinacy.DefinableWitness
import all UltimateL.Basic.Determinacy.DependentChoice
import all UltimateL.Basic.Determinacy.Elastic
import all UltimateL.Basic.Determinacy.ElementaryHulls
import all UltimateL.Basic.Determinacy.ExistsPartitionCardinals
import all UltimateL.Basic.Determinacy.ExtenderUltrapower
import all UltimateL.Basic.Determinacy.Extenders
import all UltimateL.Basic.Determinacy.FlipSets
import all UltimateL.Basic.Determinacy.Games
import all UltimateL.Basic.Determinacy.Heights
import all UltimateL.Basic.Determinacy.HomogeneousUB
import all UltimateL.Basic.Determinacy.HullsInV
import all UltimateL.Basic.Determinacy.ImagesOfReals
import all UltimateL.Basic.Determinacy.InductiveSets
import all UltimateL.Basic.Determinacy.Interleaving
import all UltimateL.Basic.Determinacy.Iterations
import all UltimateL.Basic.Determinacy.KunenMeasures
import all UltimateL.Basic.Determinacy.Ladders
import all UltimateL.Basic.Determinacy.LevelUltrapowers
import all UltimateL.Basic.Determinacy.LevelWitness
import all UltimateL.Basic.Determinacy.Lipschitz
import all UltimateL.Basic.Determinacy.MartinSteel
import all UltimateL.Basic.Determinacy.MartinSteelInV
import all UltimateL.Basic.Determinacy.MeasureChoice
import all UltimateL.Basic.Determinacy.MeasureCoding
import all UltimateL.Basic.Determinacy.ModelEmbeddings
import all UltimateL.Basic.Determinacy.Models
import all UltimateL.Basic.Determinacy.NormedTrees
import all UltimateL.Basic.Determinacy.NotExists
import all UltimateL.Basic.Determinacy.PartitionCardinals
import all UltimateL.Basic.Determinacy.PartitionMeasures
import all UltimateL.Basic.Determinacy.RealCodes
import all UltimateL.Basic.Determinacy.RealFormulas
import all UltimateL.Basic.Determinacy.RealizedCopies
import all UltimateL.Basic.Determinacy.RepresentedOrdinals
import all UltimateL.Basic.Determinacy.Rounds
import all UltimateL.Basic.Determinacy.ScaleUniformization
import all UltimateL.Basic.Determinacy.SeedMeasures
import all UltimateL.Basic.Determinacy.SequenceRecursion
import all UltimateL.Basic.Determinacy.Stretching
import all UltimateL.Basic.Determinacy.SystemOperations
import all UltimateL.Basic.Determinacy.Systems
import all UltimateL.Basic.Determinacy.TallLevels
import all UltimateL.Basic.Determinacy.Theta
import all UltimateL.Basic.Determinacy.Types
import all UltimateL.Basic.Determinacy.UltrapowerLos
import all UltimateL.Basic.Determinacy.UltrapowerModel
import all UltimateL.Basic.Determinacy.Wadge
import all UltimateL.Basic.Determinacy.WadgeDeterminacy
import all UltimateL.Basic.Determinacy.WadgeOrder
import all UltimateL.Basic.Determinacy.WeakHomogeneity
import all UltimateL.Basic.Forcing.Absorption
import all UltimateL.Basic.Forcing.BethFixed
import all UltimateL.Basic.Forcing.BoxExtension
import all UltimateL.Basic.Forcing.Closed
import all UltimateL.Basic.Forcing.Descent
import all UltimateL.Basic.Forcing.Distributive
import all UltimateL.Basic.Forcing.Evaluate
import all UltimateL.Basic.Forcing.Extension
import all UltimateL.Basic.Forcing.ExtensionAxioms
import all UltimateL.Basic.Forcing.ExtensionZFC
import all UltimateL.Basic.Forcing.Filter
import all UltimateL.Basic.Forcing.GenericExtension
import all UltimateL.Basic.Forcing.Iteration
import all UltimateL.Basic.Forcing.LevyCollapse
import all UltimateL.Basic.Forcing.NameRank
import all UltimateL.Basic.Forcing.Names
import all UltimateL.Basic.Forcing.Ordinals
import all UltimateL.Basic.Forcing.Prikry
import all UltimateL.Basic.Forcing.Quotient
import all UltimateL.Basic.Forcing.Relation
import all UltimateL.Basic.Forcing.SetExtension
import all UltimateL.Basic.Forcing.SmallExtensions
import all UltimateL.Basic.Forcing.SmallForcing
import all UltimateL.Basic.Forcing.SymmetricChain
import all UltimateL.Basic.Forcing.SymmetricCollapse
import all UltimateL.Basic.Forcing.Transfer
import all UltimateL.Basic.Forcing.UniformRelation
import all UltimateL.Basic.HODWoodin.BoundedWoodin
import all UltimateL.Basic.HODWoodin.ConeDeterminacy
import all UltimateL.Basic.HODWoodin.ConeDichotomy
import all UltimateL.Basic.HODWoodin.ConeExtender
import all UltimateL.Basic.HODWoodin.ConeInaccessible
import all UltimateL.Basic.HODWoodin.ConeWoodin
import all UltimateL.Basic.HODWoodin.DegreeModels
import all UltimateL.Basic.HODWoodin.DegreePrikry
import all UltimateL.Basic.HODWoodin.GenericPreservation
import all UltimateL.Basic.HODWoodin.LargeSets
import all UltimateL.Basic.HODWoodin.LevelFacts
import all UltimateL.Basic.HODWoodin.ReflectionCodes
import all UltimateL.Basic.HODWoodin.ReflectionFunction
import all UltimateL.Basic.HODWoodin.StrongNormality
import all UltimateL.Basic.HODWoodin.StrongNormalityCore
import all UltimateL.Basic.HODWoodin.SymmetricReals
import all UltimateL.Basic.HODWoodin.Vopenka
import all UltimateL.Basic.HODWoodin.WoodinModel
import all UltimateL.Basic.OrdinalDefinability.BasisDefs
import all UltimateL.Basic.OrdinalDefinability.BasisUB
import all UltimateL.Basic.OrdinalDefinability.Defs
import all UltimateL.Basic.OrdinalDefinability.HOD
import all UltimateL.Basic.OrdinalDefinability.HODL
import all UltimateL.Basic.OrdinalDefinability.Hulls
import all UltimateL.Basic.OrdinalDefinability.InL
import all UltimateL.Basic.OrdinalDefinability.MeasuresAboveTheta
import all UltimateL.Basic.OrdinalDefinability.NoMeasure
import all UltimateL.Basic.Reflection.CompareTrees
import all UltimateL.Basic.Reflection.ConeBranches
import all UltimateL.Basic.Reflection.ConeUltrapower
import all UltimateL.Basic.Reflection.GenericBranches
import all UltimateL.Basic.Reflection.HullLevel
import all UltimateL.Basic.Reflection.HullStatement
import all UltimateL.Basic.Reflection.LevelReduction
import all UltimateL.Basic.Reflection.Main
import all UltimateL.Basic.Reflection.PointedCodes
import all UltimateL.Basic.Reflection.PointedReal
import all UltimateL.Basic.Reflection.PrikryTrees
import all UltimateL.Basic.Reflection.SectionTrees
import all UltimateL.Basic.Reflection.Setting
import all UltimateL.Basic.Reflection.StationaryMissedSets
import all UltimateL.Basic.Reflection.SymmetricExtension
import all UltimateL.Basic.Reflection.SymmetricLevel
import all UltimateL.Basic.Reflection.UltrapowerTreeAbsoluteness
import all UltimateL.Basic.Reflection.WoodinModelTrees
import all UltimateL.Basic.SetTheory.Axioms
import all UltimateL.Basic.SetTheory.BethFixed
import all UltimateL.Basic.SetTheory.BrouwerKleene
import all UltimateL.Basic.SetTheory.Cardinals
import all UltimateL.Basic.SetTheory.Choice
import all UltimateL.Basic.SetTheory.ClassReflection
import all UltimateL.Basic.SetTheory.ClassStructure
import all UltimateL.Basic.SetTheory.Closure
import all UltimateL.Basic.SetTheory.Club
import all UltimateL.Basic.SetTheory.Collapse
import all UltimateL.Basic.SetTheory.Constructible
import all UltimateL.Basic.SetTheory.ConstructibleChoice
import all UltimateL.Basic.SetTheory.ConstructibleCodes
import all UltimateL.Basic.SetTheory.ConstructibleModel
import all UltimateL.Basic.SetTheory.Definability
import all UltimateL.Basic.SetTheory.DefnAttr
import all UltimateL.Basic.SetTheory.Delta0
import all UltimateL.Basic.SetTheory.Delta0Embeddings
import all UltimateL.Basic.SetTheory.DerivedMeasures
import all UltimateL.Basic.SetTheory.Elementary
import all UltimateL.Basic.SetTheory.EndEmbedding
import all UltimateL.Basic.SetTheory.FinSeqOrder
import all UltimateL.Basic.SetTheory.Hessenberg
import all UltimateL.Basic.SetTheory.InnerMeasures
import all UltimateL.Basic.SetTheory.LargeCardinals
import all UltimateL.Basic.SetTheory.LeastLevel
import all UltimateL.Basic.SetTheory.Levy
import all UltimateL.Basic.SetTheory.LevyAbsoluteness
import all UltimateL.Basic.SetTheory.LevyLevels
import all UltimateL.Basic.SetTheory.Lift
import all UltimateL.Basic.SetTheory.Magidor
import all UltimateL.Basic.SetTheory.Measures
import all UltimateL.Basic.SetTheory.ModelsOfZFC
import all UltimateL.Basic.SetTheory.ModerateMeasures
import all UltimateL.Basic.SetTheory.Mostowski
import all UltimateL.Basic.SetTheory.Naturals
import all UltimateL.Basic.SetTheory.OrderType
import all UltimateL.Basic.SetTheory.Ordinals
import all UltimateL.Basic.SetTheory.RankAlgebra
import all UltimateL.Basic.SetTheory.Recursion
import all UltimateL.Basic.SetTheory.ReflectingExtension
import all UltimateL.Basic.SetTheory.Reflection
import all UltimateL.Basic.SetTheory.Satisfaction
import all UltimateL.Basic.SetTheory.SetModels
import all UltimateL.Basic.SetTheory.Sets
import all UltimateL.Basic.SetTheory.Skolem
import all UltimateL.Basic.SetTheory.SmallSets
import all UltimateL.Basic.SetTheory.Stationary
import all UltimateL.Basic.SetTheory.Submodel
import all UltimateL.Basic.SetTheory.Supercompact
import all UltimateL.Basic.SetTheory.Uniform
import all UltimateL.Basic.SetTheory.UniformAttr
import all UltimateL.Basic.SetTheory.UniformRecursion
import all UltimateL.Basic.SetTheory.UniformTerms
import all UltimateL.Basic.SetTheory.WoodinEmbeddings
import all UltimateL.Basic.SetTheory.WoodinLimit
import all UltimateL.Basic.StationaryTower.CaptureChain
import all UltimateL.Basic.StationaryTower.Defs
import all UltimateL.Basic.StationaryTower.EndExtension
import all UltimateL.Basic.StationaryTower.ExistsCollapse
import all UltimateL.Basic.StationaryTower.GenericUltrapower
import all UltimateL.Basic.StationaryTower.HullOrdinals
import all UltimateL.Basic.StationaryTower.HullPair
import all UltimateL.Basic.StationaryTower.ImageOfTrees
import all UltimateL.Basic.StationaryTower.InternalCollapse
import all UltimateL.Basic.StationaryTower.MeasureTransfer
import all UltimateL.Basic.StationaryTower.Normality
import all UltimateL.Basic.StationaryTower.OmegaClosed
import all UltimateL.Basic.StationaryTower.Ordinals
import all UltimateL.Basic.StationaryTower.SmallTowers
import all UltimateL.Basic.StationaryTower.SymmetricExtension
import all UltimateL.Basic.StationaryTower.Transfer
import all UltimateL.Basic.StationaryTower.WellFounded
import all UltimateL.Basic.StationaryTower.WoodinCapturing
import all UltimateL.Basic.Suslin.BoundingLemma
import all UltimateL.Basic.Suslin.Captured
import all UltimateL.Basic.Suslin.ClassRelations
import all UltimateL.Basic.Suslin.CodeClasses
import all UltimateL.Basic.Suslin.CodeParts
import all UltimateL.Basic.Suslin.CodedRelations
import all UltimateL.Basic.Suslin.CodesOfTypes
import all UltimateL.Basic.Suslin.ConeGame
import all UltimateL.Basic.Suslin.CriticalCodes
import all UltimateL.Basic.Suslin.EvaluatedCodes
import all UltimateL.Basic.Suslin.GoodClasses
import all UltimateL.Basic.Suslin.GoodTree
import all UltimateL.Basic.Suslin.GoodTreeDefs
import all UltimateL.Basic.Suslin.InfinitaryCodes
import all UltimateL.Basic.Suslin.LargerModel
import all UltimateL.Basic.Suslin.LargestSuslin
import all UltimateL.Basic.Suslin.LocalConditions
import all UltimateL.Basic.Suslin.NoDivergence
import all UltimateL.Basic.Suslin.NotCoSuslin
import all UltimateL.Basic.Suslin.OrdinalDeterminacy
import all UltimateL.Basic.Suslin.PointedFunctions
import all UltimateL.Basic.Suslin.PointedTrees
import all UltimateL.Basic.Suslin.SecondPeriodicity
import all UltimateL.Basic.Suslin.SmallTrees
import all UltimateL.Basic.Suslin.StrongCodes
import all UltimateL.Basic.Suslin.SuslinCoreDefs
import all UltimateL.Basic.Suslin.SuslinDescent
import all UltimateL.Basic.Suslin.SuslinOfCodes
import all UltimateL.Basic.Suslin.SuslinStructure
import all UltimateL.Basic.Suslin.SuslinTopDefs
import all UltimateL.Basic.Suslin.SuslinTrees
import all UltimateL.Basic.Suslin.SuslinTypes
import all UltimateL.Basic.Suslin.TraceList
import all UltimateL.Basic.Suslin.TraceRelations
import all UltimateL.Basic.Suslin.TreeScale
import all UltimateL.Basic.Suslin.TreeSections
import all UltimateL.Basic.Suslin.TreeTypes
import all UltimateL.Basic.Suslin.TypeClassBound
import all UltimateL.Basic.Suslin.TypeCodeLength
import all UltimateL.Basic.Suslin.TypeSemiscale
import all UltimateL.Basic.Suslin.WellorderedUnions
import all UltimateL.Basic.Ultrapower.Los
import all UltimateL.Basic.UniversallyBaire.Absoluteness
import all UltimateL.Basic.UniversallyBaire.Agreement
import all UltimateL.Basic.UniversallyBaire.BelowLimit
import all UltimateL.Basic.UniversallyBaire.BranchMeasures
import all UltimateL.Basic.UniversallyBaire.ClosedForcing
import all UltimateL.Basic.UniversallyBaire.Closure
import all UltimateL.Basic.UniversallyBaire.CollapseReduction
import all UltimateL.Basic.UniversallyBaire.CountableSystem
import all UltimateL.Basic.UniversallyBaire.Defs
import all UltimateL.Basic.UniversallyBaire.ExistsTrees
import all UltimateL.Basic.UniversallyBaire.Flip
import all UltimateL.Basic.UniversallyBaire.FlipOfChoice
import all UltimateL.Basic.UniversallyBaire.GenericPoints
import all UltimateL.Basic.UniversallyBaire.HomogeneousRanks
import all UltimateL.Basic.UniversallyBaire.HomogeneousTrees
import all UltimateL.Basic.UniversallyBaire.InitialTrees
import all UltimateL.Basic.UniversallyBaire.MartinSolovay
import all UltimateL.Basic.UniversallyBaire.MeasureSystem
import all UltimateL.Basic.UniversallyBaire.MissedNames
import all UltimateL.Basic.UniversallyBaire.MissedSets
import all UltimateL.Basic.UniversallyBaire.OfTrees
import all UltimateL.Basic.UniversallyBaire.Pi2
import all UltimateL.Basic.UniversallyBaire.Preservation
import all UltimateL.Basic.UniversallyBaire.RealQuantifiers
import all UltimateL.Basic.UniversallyBaire.Semiscales
import all UltimateL.Basic.UniversallyBaire.SmallExtensionMeasures
import all UltimateL.Basic.UniversallyBaire.SuslinSets
import all UltimateL.Basic.UniversallyBaire.SystemTrees
import all UltimateL.Basic.UniversallyBaire.Threads
import all UltimateL.Basic.UniversallyBaire.TreeAbsoluteness
import all UltimateL.Basic.UniversallyBaire.Trees
import all UltimateL.External.Larson.Agreement
import all UltimateL.External.Steel.GenericEmbedding
import all UltimateL.External.Woodin.Defs
import all UltimateL.External.Woodin.NotSealedProof
import all UltimateL.External.Woodin.ReflectedSentence
import all UltimateL.External.Woodin.ReflectionTheoremProof
import all UltimateL.External.Woodin.Sealing
import all UltimateL.External.Woodin.UncodedReal
import all UltimateL.External.Woodin.WeakSealing
import all UltimateL.MainResults
import all UltimateL.Section2.Capturing
import all UltimateL.Section2.Cofinality
import all UltimateL.Section2.Collapse
import all UltimateL.Section2.Covering
import all UltimateL.Section2.DirectArgument
import all UltimateL.Section2.Equality
import all UltimateL.Section2.ExistsFrame
import all UltimateL.Section2.Frame
import all UltimateL.Section2.KeyUltrapower
import all UltimateL.Section2.MainTheorem
import all UltimateL.Section2.Poset
import all UltimateL.Section2.SelfGeneric
import all UltimateL.Section2.Theorem2_1
import all UltimateL.Section2.Transfer
import all UltimateL.Section3.Closure
import all UltimateL.Section3.Conjecture
import all UltimateL.Section3.Inclusion
import all UltimateL.Section3.Sealing
import all UltimateL.Section3.Sealing2

/-!
# The definitions behind the main results

Run with `lake env lean scripts/ChallengeDefs.lean` after `lake build`. It writes to `.lake/challenge_defs.tsv` the definitions of the library
that the statements of the main results use, directly or through other definitions, each with its module. `scripts/make_challenge.py` copies
them into the Challenge.
-/

open Lean Elab Command

/-- The main results. -/
meta def mainResults : List Name :=
  [`SetModel.exists_isGenExt, `SetModel.IsGenExt.exists_equiv_of, `UltimateL.main_theorem2_1, `UltimateL.main_towerSealing_full,
    `UltimateL.main_theorem3_4, `UltimateL.theorem3_7, `UltimateL.corollary3_8, `UltimateL.not_isUltimateL_of_weakExtender,
    `UltimateL.corollary3_9]

/-- Whether `n` is declared in the library. -/
meta def inLibrary (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`UltimateL).isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false

/-- The constants that the statement of `n` uses, or its value if it is a definition. -/
meta def used (env : Environment) (root : Bool) (n : Name) : Array Name :=
  match env.find? n with
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some (.opaqueInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some c => if root || c.isCtor then c.type.getUsedConstants else c.type.getUsedConstants
  | none => #[]

run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut stack : List (Name × Bool) := mainResults.map (·, true)
  let mut rows : Array String := #[]
  while true do
    match stack with
    | [] => break
    | (n, root) :: rest =>
      stack := rest
      if seen.contains n || !inLibrary env n then continue
      seen := seen.insert n
      let kind := if env.isProjectionFn n || n.isInternalDetail || Meta.isMatcherCore env n then "generated" else match env.find? n with
        | some (.defnInfo _) => "def" | some (.thmInfo _) => "theorem" | some (.inductInfo _) => "inductive"
        | some (.ctorInfo _) => "constructor" | some (.recInfo _) => "recursor" | some (.axiomInfo _) => "axiom"
        | _ => "other"
      unless root do
        let m := env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!
        rows := rows.push s!"{kind}\t{n}\t{m}"
      stack := (used env root n).toList.map (·, false) ++ stack
  IO.FS.writeFile ".lake/challenge_defs.tsv" ("\n".intercalate rows.toList ++ "\n")
  logInfo m!"{rows.size} constants"
