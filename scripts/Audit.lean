module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all DerivedModel.Basic.Absorption
import all DerivedModel.Basic.CollapseOmega
import all DerivedModel.Basic.Constructible
import all DerivedModel.Basic.ExternalSeparation
import all DerivedModel.Basic.FiniteSequences
import all DerivedModel.Basic.ForcedSets
import all DerivedModel.Basic.HCFormulas
import all DerivedModel.Basic.HCStructure
import all DerivedModel.Basic.HCTransfer
import all DerivedModel.Basic.Homogeneous
import all DerivedModel.Basic.SetCodes
import all DerivedModel.Basic.SigmaOne
import all DerivedModel.Basic.SmallGames
import all DerivedModel.Basic.UniformEvaluation
import all DerivedModel.Basic.WadgeHulls
import all DerivedModel.Section2.AbsComplFormula
import all DerivedModel.Section2.Closure
import all DerivedModel.Section2.ClosureMeasures
import all DerivedModel.Section2.ClosureProducts
import all DerivedModel.Section2.ClosureSystems
import all DerivedModel.Section2.Defs
import all DerivedModel.Section2.MartinSolovay
import all DerivedModel.Section2.MartinSolovayLinked
import all DerivedModel.Section2.MartinSolovayRanks
import all DerivedModel.Section2.MartinSolovaySmall
import all DerivedModel.Section2.MartinSolovayTrees
import all DerivedModel.Section2.MartinSolovayWeak
import all DerivedModel.Section2.MeasureLemmas
import all DerivedModel.Section2.Measures
import all DerivedModel.Section2.Proposition2_5
import all DerivedModel.Section2.Proposition2_5Games
import all DerivedModel.Section2.Proposition2_5Trees
import all DerivedModel.Section2.Ultrapowers
import all DerivedModel.Section2.WeakHomogeneity
import all DerivedModel.Section2.WeakHomogeneityScheme
import all DerivedModel.Section2.WeakHomogeneityTree
import all DerivedModel.Section3.Closure
import all DerivedModel.Section3.ClosureClopen
import all DerivedModel.Section3.ClosureComb
import all DerivedModel.Section3.ClosureExists
import all DerivedModel.Section3.ClosureExt
import all DerivedModel.Section3.ClosureHom
import all DerivedModel.Section3.ClosureReal
import all DerivedModel.Section3.ClosureRemark
import all DerivedModel.Section3.ClosureTransfer
import all DerivedModel.Section3.ClosureTrees
import all DerivedModel.Section3.ClosureWadge
import all DerivedModel.Section3.ClosureWoodin
import all DerivedModel.Section3.Defs
import all DerivedModel.Section3.MartinSteelFamilies
import all DerivedModel.Section3.Theorem3_1
import all DerivedModel.Section3.Theorem3_1Family
import all DerivedModel.Section3.Theorem3_1Push
import all DerivedModel.Section3.Theorem3_1Systems
import all DerivedModel.Section4.Statements
import all DerivedModel.Section4.Strong
import all DerivedModel.Section4.StrongAt
import all DerivedModel.Section4.StrongCol
import all DerivedModel.Section4.StrongHull
import all DerivedModel.Section4.StrongIter
import all DerivedModel.Section4.StrongLift
import all DerivedModel.Section4.StrongMS
import all DerivedModel.Section4.StrongPairs
import all DerivedModel.Section4.StrongPull
import all DerivedModel.Section4.StrongTree
import all DerivedModel.Section4.WoodinCollapse
import all DerivedModel.Section4.WoodinCountable
import all DerivedModel.Section4.WoodinGeneric
import all DerivedModel.Section4.WoodinMeasures
import all DerivedModel.Section4.WoodinReduction
import all DerivedModel.Section4.WoodinReflecting
import all DerivedModel.Section4.WoodinSubmodel
import all DerivedModel.Section4.WoodinSums
import all DerivedModel.Section4.WoodinTowers
import all DerivedModel.Section5.Corollary5_6
import all DerivedModel.Section5.Defs
import all DerivedModel.Section5.Homogeneity
import all DerivedModel.Section5.HomogeneityOrdinals
import all DerivedModel.Section5.HomogeneitySmall
import all DerivedModel.Section5.HomogeneitySupport
import all DerivedModel.Section5.HomogeneityTower
import all DerivedModel.Section5.HomogeneityTrees
import all DerivedModel.Section5.LeftmostScale
import all DerivedModel.Section5.Shoenfield
import all DerivedModel.Section5.Theorem5_3
import all DerivedModel.Section5.Theorem5_3FixedPoint
import all DerivedModel.Section5.TreeProduction
import all DerivedModel.Section5.TreeProductionAtomic
import all DerivedModel.Section5.TreeProductionClub
import all DerivedModel.Section5.TreeProductionCodes
import all DerivedModel.Section5.TreeProductionForcing
import all DerivedModel.Section5.TreeProductionHulls
import all DerivedModel.Section5.TreeProductionLevy
import all DerivedModel.Section5.TreeProductionLift
import all DerivedModel.Section5.TreeProductionNormal
import all DerivedModel.Section5.TreeProductionReflect
import all DerivedModel.Section5.TreeProductionSearch
import all DerivedModel.Section5.TreeProductionSetForcing
import all DerivedModel.Section5.TreeProductionSigma12
import all DerivedModel.Section5.TreeProductionStages
import all DerivedModel.Section5.TreeProductionUltrapower
import all DerivedModel.Section5.TreeProductionUnion
import all DerivedModel.Section6.Continuation
import all DerivedModel.Section6.Correctness
import all DerivedModel.Section6.Defs
import all DerivedModel.Section6.HomWadge
import all DerivedModel.Section6.RstarForcing
import all DerivedModel.Section6.UniversalFormula
import all DerivedModel.Section7.ADPlusGames
import all DerivedModel.Section7.ADPlusMeasure
import all DerivedModel.Section7.ADPlusPeriodicity
import all DerivedModel.Section7.ADPlusSuslin
import all DerivedModel.Section7.ADPlusTransfer
import all DerivedModel.Section7.Capturing
import all DerivedModel.Section7.Defs
import all DerivedModel.Section7.GenericUltrapower
import all DerivedModel.Section7.Homstar
import all DerivedModel.Section7.HomstarScales
import all DerivedModel.Section7.Lemma7_4
import all DerivedModel.Section7.Lemma7_4Case1
import all DerivedModel.Section7.Lemma7_4Case2
import all DerivedModel.Section7.Lemma7_4Claim
import all DerivedModel.Section7.Lemma7_4Claim3
import all DerivedModel.Section7.Lemma7_4Claim4
import all DerivedModel.Section7.Lemma7_4Collapse
import all DerivedModel.Section7.Lemma7_4Compare
import all DerivedModel.Section7.Lemma7_4Initial
import all DerivedModel.Section7.Lemma7_4Models
import all DerivedModel.Section7.Lemma7_4Production
import all DerivedModel.Section7.Lemma7_4Rank
import all DerivedModel.Section7.Lemma7_4Sharp
import all DerivedModel.Section7.Lemma7_4Span
import all DerivedModel.Section7.Lemma7_4Star
import all DerivedModel.Section7.Lemma7_4Wadge
import all DerivedModel.Section7.Lemma7_4Witness
import all DerivedModel.Section7.Lemma7_6
import all DerivedModel.Section7.Lemma7_6Clauses
import all DerivedModel.Section7.Lemma7_6Defs
import all DerivedModel.Section7.Lemma7_6Homstar
import all DerivedModel.Section7.Lemma7_6Hull
import all DerivedModel.Section7.Lemma7_6Matching
import all DerivedModel.Section7.Lemma7_6Solution
import all DerivedModel.Section7.Lemma7_6Stages
import all DerivedModel.Section7.Lemma7_6System
import all DerivedModel.Section7.Lemma7_6Systems
import all DerivedModel.Section7.Lemma7_6Transfer
import all DerivedModel.Section7.Lemma7_6Ultrafilter
import all DerivedModel.Section7.Lemma7_6Values
import all DerivedModel.Section7.Reflection
import all DerivedModel.Section7.ReflectionCodes
import all DerivedModel.Section7.ReflectionDecided
import all DerivedModel.Section7.ReflectionDefinability
import all DerivedModel.Section7.ReflectionElementary
import all DerivedModel.Section7.ReflectionHomogeneity
import all DerivedModel.Section7.ReflectionParameters
import all DerivedModel.Section7.ReflectionStages
import all DerivedModel.Section7.ReflectionSwaps
import all DerivedModel.Section7.Rstar
import all DerivedModel.Section7.SymmetricExtensions
import all DerivedModel.Section7.SymmetricHull
import all DerivedModel.Section7.SymmetricMatching
import all DerivedModel.Section7.Theorem7_1
import all DerivedModel.Section7.Theorem7_1ADPlus
import all DerivedModel.Section7.Theorem7_1Borel
import all DerivedModel.Section7.Theorem7_1Codes
import all DerivedModel.Section7.Theorem7_1Converse
import all DerivedModel.Section7.Theorem7_1Determinacy
import all DerivedModel.Section7.Theorem7_1Homstar
import all DerivedModel.Section7.Theorem7_1OrdDet
import all DerivedModel.Section7.Theorem7_2Inner
import all DerivedModel.Section7.Theorem7_2SuslinTop
import all DerivedModel.Section8.Defs
import all DerivedModel.Section8.Lemma8_2
import all DerivedModel.Section8.Lemma8_2Basis
import all DerivedModel.Section8.Lemma8_2Counterexample
import all DerivedModel.Section8.Lemma8_2Formulas
import all DerivedModel.Section8.Lemma8_2Model
import all DerivedModel.Section8.Lemma8_2Tree
import all DerivedModel.Section8.Lemma8_2Union
import all DerivedModel.Section8.Lemma8_3
import all DerivedModel.Section8.Lemma8_3Levels
import all DerivedModel.Section8.Lemma8_3OmegaLevel
import all DerivedModel.Section8.Lemma8_3Scale
import all DerivedModel.Section8.Lemma8_3ScaleTree
import all DerivedModel.Section8.Lemma8_3Trees
import all DerivedModel.Section8.Lemma8_3Wadge
import all DerivedModel.Section8.Lemma8_8
import all DerivedModel.Section8.Lemma8_8Defs
import all DerivedModel.Section8.Lemma8_8Local
import all DerivedModel.Section8.Lemma8_8Stages
import all DerivedModel.Section8.Lemma8_8Systems
import all DerivedModel.Section8.Measures
import all DerivedModel.Section8.MeasuresOrder
import all DerivedModel.Section8.MeasuresSuslin
import all DerivedModel.Section8.PartitionFlip
import all DerivedModel.Section8.PartitionIndexed
import all DerivedModel.Section8.Remark8_4Level
import all DerivedModel.Section8.Theorem8_1Hull
import all DerivedModel.Section8.Theorem8_1Level
import all DerivedModel.Section8.Theorem8_1Types
import all DerivedModel.Section8.Theorem8_5Codes
import all DerivedModel.Section8.Theorem8_5Compatibility
import all DerivedModel.Section8.Theorem8_5Game
import all DerivedModel.Section8.Theorem8_5Norms
import all DerivedModel.Section8.Theorem8_5Towers
import all DerivedModel.Section8.Theorem8_5Tree
import all DerivedModel.Section8.Theorem8_5Ultrafilter
import all DerivedModel.Section8.Theorem8_5Witness
import all DerivedModel.Section9.Defs
import all DerivedModel.Section9.Lemma9_4
import all DerivedModel.Section9.Theorem9_1
import all DerivedModel.Section9.Theorem9_1Conditions
import all DerivedModel.Section9.Theorem9_1Game
import all DerivedModel.Section9.Theorem9_1Measure
import all DerivedModel.Section9.Theorem9_1Rank
import all DerivedModel.Section9.Theorem9_2Game
import all DerivedModel.Section9.Theorem9_2Ultrapower
import all DerivedModel.Section9.Theorem9_3
import all DerivedModel.Section9.Theorem9_3Collapse
import all DerivedModel.Section9.Theorem9_3Definable
import all DerivedModel.Section9.Theorem9_3Extender
import all DerivedModel.Section9.Theorem9_3Stages
import all DerivedModel.Section9.Theorem9_3Trees
import all DerivedModel.Section9.Theorem9_3Uniform
import all DerivedModel.Sharp.Absolute
import all DerivedModel.Sharp.Countable
import all DerivedModel.Sharp.Defs
import all DerivedModel.Sharp.Env
import all DerivedModel.Sharp.Existence
import all DerivedModel.Sharp.ExistenceClub
import all DerivedModel.Sharp.ExistenceLevels
import all DerivedModel.Sharp.ExistenceNormal
import all DerivedModel.Sharp.ExistenceRemarkable
import all DerivedModel.Sharp.ExistenceSmall
import all DerivedModel.Sharp.Formula
import all DerivedModel.Sharp.Gam
import all DerivedModel.Sharp.HC
import all DerivedModel.Sharp.Local
import all DerivedModel.Sharp.Remarkable
import all DerivedModel.Sharp.Statements
import all DerivedModel.Sharp.Stretch
import all DerivedModel.Sharp.Types
import all DerivedModel.Sharp.Unique
import all DerivedModel.Sharp.Wadge
import all DerivedModel.Sharp.Witness
import all Larson2012.Basic.ChangModel.Basic
import all Larson2012.Basic.ChangModel.Comparison
import all Larson2012.Basic.ChangModel.Defs
import all Larson2012.Basic.ChangModel.Uniform
import all Larson2012.Basic.Forcing.CollapseFilters
import all Larson2012.Basic.Forcing.Defs
import all Larson2012.Basic.Forcing.DenseEmbeddings
import all Larson2012.Basic.SetTheory.Beth
import all Larson2012.Basic.SetTheory.CardinalArithmetic
import all Larson2012.Basic.SetTheory.ConstructibleFragment
import all Larson2012.Basic.SetTheory.CoveredCollapse
import all Larson2012.Basic.SetTheory.DefinableIn
import all Larson2012.Basic.SetTheory.DefinableInAttr
import all Larson2012.Basic.SetTheory.DependentChoice
import all Larson2012.Basic.SetTheory.ElementarySubmodelDefs
import all Larson2012.Basic.SetTheory.ElementarySubmodels
import all Larson2012.Basic.SetTheory.FiniteSequences
import all Larson2012.Basic.SetTheory.Levels
import all Larson2012.Basic.SetTheory.LevyExtension
import all Larson2012.Basic.SetTheory.Measurable
import all Larson2012.Basic.SetTheory.NormalUltrapower
import all Larson2012.Basic.SetTheory.RegularityProperties
import all Larson2012.Basic.SetTheory.RestrictedEmbeddings
import all Larson2012.Basic.SetTheory.SeqClosure
import all Larson2012.Basic.SetTheory.SeqHull
import all Larson2012.Basic.SetTheory.SkolemClosure
import all Larson2012.Basic.SetTheory.SkolemFunctions
import all Larson2012.Basic.SetTheory.StationaryOrdinals
import all Larson2012.Basic.SetTheory.Structures
import all Larson2012.Basic.SetTheory.SubmodelCollapse
import all Larson2012.Basic.StationarySets.ClosedSequences
import all Larson2012.Basic.StationarySets.Clubs
import all Larson2012.Basic.StationarySets.Defs
import all Larson2012.Basic.StationarySets.ElementaryTraces
import all Larson2012.Basic.StationarySets.StationarySets
import all Larson2012.Basic.StationaryTower.Conditions
import all Larson2012.Basic.StationaryTower.Defs
import all Larson2012.Basic.StationaryTower.Generics
import all Larson2012.Basic.StationaryTower.Ultrapower
import all Larson2012.ChangModel.DirectLimit
import all Larson2012.ChangModel.TowerExtension
import all Larson2012.CompletelyJonsson.Antichains
import all Larson2012.CompletelyJonsson.Basic
import all Larson2012.CompletelyJonsson.CollapsedSubmodels
import all Larson2012.CompletelyJonsson.ConditionSplitting
import all Larson2012.CompletelyJonsson.LocalFormula
import all Larson2012.CompletelyJonsson.MeasurableHulls
import all Larson2012.CompletelyJonsson.WoodinLimit
import all Larson2012.Defs
import all Larson2012.External.ForemanMagidor.MutualStationarity
import all Larson2012.External.Presat.EndExtension
import all Larson2012.External.Presat.NormalMeasure
import all Larson2012.External.Woodin.CountableTower
import all Larson2012.Factoring.Factoring
import all Larson2012.Factoring.GeneratedSubmodels
import all Larson2012.Factoring.Restriction
import all Larson2012.Factoring.SelfGeneric
import all Larson2012.StationaryTower.CardinalConditions
import all Larson2012.StationaryTower.CriticalPointLemmas
import all Larson2012.StationaryTower.GenericEmbedding
import all Larson2012.StationaryTower.GenericUltrapower
import all Larson2012.StationaryTower.StationarySets
import all Larson2012.StationaryTower.WellfoundedPart
import all Larson2012.Wellfoundedness.CapturingChains
import all Larson2012.Wellfoundedness.CapturingEmbeddings
import all Larson2012.Wellfoundedness.ClosedSequences
import all Larson2012.Wellfoundedness.Closure
import all Larson2012.Wellfoundedness.CollapseClosure
import all Larson2012.Wellfoundedness.CollapseMap
import all Larson2012.Wellfoundedness.DecidingAntichains
import all Larson2012.Wellfoundedness.ExistsCollapse
import all Larson2012.Wellfoundedness.FullTower
import all Larson2012.Wellfoundedness.SemiProper
import all Larson2012.Wellfoundedness.SemiProperLevels
import all Larson2012.Wellfoundedness.SizeTowerCollapse
import all Larson2012.Wellfoundedness.StronglyCompactSemiProper
import all Larson2012.Wellfoundedness.SupercompactMeasures
import all Larson2012.Wellfoundedness.SupercompactSemiProper
import all Larson2012.Wellfoundedness.SupremaAntichain
import all Larson2012.Wellfoundedness.SupremaConditions
import all SetModel.Determinacy.AdmissibleNorm
import all SetModel.Determinacy.AxiomOfDeterminacy
import all SetModel.Determinacy.BranchContradiction
import all SetModel.Determinacy.BranchStages
import all SetModel.Determinacy.CodedModels
import all SetModel.Determinacy.CodingComplexity
import all SetModel.Determinacy.CodingLemma
import all SetModel.Determinacy.CodingStep
import all SetModel.Determinacy.CofinalEmbeddings
import all SetModel.Determinacy.ConeMeasure
import all SetModel.Determinacy.Cones
import all SetModel.Determinacy.Construction
import all SetModel.Determinacy.ContinuouslyIllfounded
import all SetModel.Determinacy.CopyMaps
import all SetModel.Determinacy.DefinableWitness
import all SetModel.Determinacy.DependentChoice
import all SetModel.Determinacy.Elastic
import all SetModel.Determinacy.ElementaryHulls
import all SetModel.Determinacy.ExistsPartitionCardinals
import all SetModel.Determinacy.ExtenderUltrapower
import all SetModel.Determinacy.Extenders
import all SetModel.Determinacy.FlipSets
import all SetModel.Determinacy.Games
import all SetModel.Determinacy.Heights
import all SetModel.Determinacy.HomogeneousUB
import all SetModel.Determinacy.HullsInV
import all SetModel.Determinacy.ImagesOfReals
import all SetModel.Determinacy.InductiveSets
import all SetModel.Determinacy.Interleaving
import all SetModel.Determinacy.Iterations
import all SetModel.Determinacy.KunenMeasures
import all SetModel.Determinacy.Ladders
import all SetModel.Determinacy.LevelUltrapowers
import all SetModel.Determinacy.LevelWitness
import all SetModel.Determinacy.Lipschitz
import all SetModel.Determinacy.MartinSteel
import all SetModel.Determinacy.MartinSteelInV
import all SetModel.Determinacy.MeasureChoice
import all SetModel.Determinacy.MeasureCoding
import all SetModel.Determinacy.ModelEmbeddings
import all SetModel.Determinacy.Models
import all SetModel.Determinacy.NormedTrees
import all SetModel.Determinacy.NotExists
import all SetModel.Determinacy.PartitionCardinals
import all SetModel.Determinacy.PartitionMeasures
import all SetModel.Determinacy.RealCodes
import all SetModel.Determinacy.RealFormulas
import all SetModel.Determinacy.RealizedCopies
import all SetModel.Determinacy.RepresentedOrdinals
import all SetModel.Determinacy.Rounds
import all SetModel.Determinacy.ScaleUniformization
import all SetModel.Determinacy.SeedMeasures
import all SetModel.Determinacy.SequenceRecursion
import all SetModel.Determinacy.Stretching
import all SetModel.Determinacy.SystemOperations
import all SetModel.Determinacy.Systems
import all SetModel.Determinacy.TallLevels
import all SetModel.Determinacy.Theta
import all SetModel.Determinacy.Types
import all SetModel.Determinacy.UltrapowerLos
import all SetModel.Determinacy.UltrapowerModel
import all SetModel.Determinacy.Wadge
import all SetModel.Determinacy.WadgeDeterminacy
import all SetModel.Determinacy.WadgeOrder
import all SetModel.Determinacy.WeakHomogeneity
import all SetModel.Embeddings.ClassEmbeddings
import all SetModel.Embeddings.Cofinality
import all SetModel.Embeddings.CompleteUltrapower
import all SetModel.Embeddings.ElementaryMaps
import all SetModel.Embeddings.InnerModels
import all SetModel.Embeddings.Jonsson
import all SetModel.Embeddings.KunenInconsistency
import all SetModel.Embeddings.PredicateSatisfaction
import all SetModel.Embeddings.Relativization
import all SetModel.Embeddings.SetEmbeddings
import all SetModel.Embeddings.SingularCardinals
import all SetModel.Embeddings.Splitting
import all SetModel.Embeddings.StationarySets
import all SetModel.Embeddings.StronglyCompact
import all SetModel.Embeddings.Transfer
import all SetModel.Forcing.Absorption
import all SetModel.Forcing.BethFixed
import all SetModel.Forcing.BoxExtension
import all SetModel.Forcing.Closed
import all SetModel.Forcing.Descent
import all SetModel.Forcing.Distributive
import all SetModel.Forcing.Evaluate
import all SetModel.Forcing.Extension
import all SetModel.Forcing.ExtensionAxioms
import all SetModel.Forcing.ExtensionZFC
import all SetModel.Forcing.Filter
import all SetModel.Forcing.GenericExtension
import all SetModel.Forcing.Iteration
import all SetModel.Forcing.LevyCollapse
import all SetModel.Forcing.NameRank
import all SetModel.Forcing.Names
import all SetModel.Forcing.Ordinals
import all SetModel.Forcing.Prikry
import all SetModel.Forcing.Quotient
import all SetModel.Forcing.Relation
import all SetModel.Forcing.SetExtension
import all SetModel.Forcing.SmallExtensions
import all SetModel.Forcing.SmallForcing
import all SetModel.Forcing.SymmetricChain
import all SetModel.Forcing.SymmetricCollapse
import all SetModel.Forcing.Transfer
import all SetModel.Forcing.UniformRelation
import all SetModel.HODWoodin.BoundedWoodin
import all SetModel.HODWoodin.ConeDeterminacy
import all SetModel.HODWoodin.ConeDichotomy
import all SetModel.HODWoodin.ConeExtender
import all SetModel.HODWoodin.ConeInaccessible
import all SetModel.HODWoodin.ConeWoodin
import all SetModel.HODWoodin.DegreeModels
import all SetModel.HODWoodin.DegreePrikry
import all SetModel.HODWoodin.GenericPreservation
import all SetModel.HODWoodin.LargeSets
import all SetModel.HODWoodin.LevelFacts
import all SetModel.HODWoodin.ReflectionCodes
import all SetModel.HODWoodin.ReflectionFunction
import all SetModel.HODWoodin.StrongNormality
import all SetModel.HODWoodin.StrongNormalityCore
import all SetModel.HODWoodin.SymmetricReals
import all SetModel.HODWoodin.Vopenka
import all SetModel.HODWoodin.WoodinModel
import all SetModel.OrdinalDefinability.BasisDefs
import all SetModel.OrdinalDefinability.BasisUB
import all SetModel.OrdinalDefinability.Defs
import all SetModel.OrdinalDefinability.HOD
import all SetModel.OrdinalDefinability.HODL
import all SetModel.OrdinalDefinability.Hulls
import all SetModel.OrdinalDefinability.InL
import all SetModel.OrdinalDefinability.MeasuresAboveTheta
import all SetModel.OrdinalDefinability.NoMeasure
import all SetModel.Reflection.CompareTrees
import all SetModel.Reflection.ConeBranches
import all SetModel.Reflection.ConeUltrapower
import all SetModel.Reflection.GenericBranches
import all SetModel.Reflection.HullLevel
import all SetModel.Reflection.HullStatement
import all SetModel.Reflection.LevelReduction
import all SetModel.Reflection.Main
import all SetModel.Reflection.PointedCodes
import all SetModel.Reflection.PointedReal
import all SetModel.Reflection.PrikryTrees
import all SetModel.Reflection.SectionTrees
import all SetModel.Reflection.Setting
import all SetModel.Reflection.StationaryMissedSets
import all SetModel.Reflection.SymmetricExtension
import all SetModel.Reflection.SymmetricLevel
import all SetModel.Reflection.UltrapowerTreeAbsoluteness
import all SetModel.Reflection.WoodinModelTrees
import all SetModel.SetTheory.Axioms
import all SetModel.SetTheory.BethFixed
import all SetModel.SetTheory.Bijections
import all SetModel.SetTheory.BrouwerKleene
import all SetModel.SetTheory.Cardinals
import all SetModel.SetTheory.Choice
import all SetModel.SetTheory.ClassReflection
import all SetModel.SetTheory.ClassStructure
import all SetModel.SetTheory.Closure
import all SetModel.SetTheory.Club
import all SetModel.SetTheory.Collapse
import all SetModel.SetTheory.Constructible
import all SetModel.SetTheory.ConstructibleChoice
import all SetModel.SetTheory.ConstructibleCodes
import all SetModel.SetTheory.ConstructibleModel
import all SetModel.SetTheory.Definability
import all SetModel.SetTheory.DefnAttr
import all SetModel.SetTheory.Delta0
import all SetModel.SetTheory.Delta0Embeddings
import all SetModel.SetTheory.DerivedMeasures
import all SetModel.SetTheory.Elementary
import all SetModel.SetTheory.EndEmbedding
import all SetModel.SetTheory.EndEmbeddingFactor
import all SetModel.SetTheory.FinSeqOrder
import all SetModel.SetTheory.Hessenberg
import all SetModel.SetTheory.InnerMeasures
import all SetModel.SetTheory.LargeCardinals
import all SetModel.SetTheory.LeastLevel
import all SetModel.SetTheory.Levy
import all SetModel.SetTheory.LevyAbsoluteness
import all SetModel.SetTheory.LevyLevels
import all SetModel.SetTheory.Lift
import all SetModel.SetTheory.Magidor
import all SetModel.SetTheory.Measures
import all SetModel.SetTheory.ModelsOfZFC
import all SetModel.SetTheory.ModerateMeasures
import all SetModel.SetTheory.Mostowski
import all SetModel.SetTheory.Naturals
import all SetModel.SetTheory.OrderType
import all SetModel.SetTheory.Ordinals
import all SetModel.SetTheory.RankAlgebra
import all SetModel.SetTheory.Recursion
import all SetModel.SetTheory.ReflectingExtension
import all SetModel.SetTheory.Reflection
import all SetModel.SetTheory.Satisfaction
import all SetModel.SetTheory.SetModels
import all SetModel.SetTheory.Sets
import all SetModel.SetTheory.Skolem
import all SetModel.SetTheory.SmallSets
import all SetModel.SetTheory.Stationary
import all SetModel.SetTheory.Submodel
import all SetModel.SetTheory.Supercompact
import all SetModel.SetTheory.Uniform
import all SetModel.SetTheory.UniformAttr
import all SetModel.SetTheory.UniformRecursion
import all SetModel.SetTheory.UniformTerms
import all SetModel.SetTheory.WoodinEmbeddings
import all SetModel.SetTheory.WoodinLimit
import all SetModel.StationaryTower.CaptureChain
import all SetModel.StationaryTower.Defs
import all SetModel.StationaryTower.EndExtension
import all SetModel.StationaryTower.ExistsCollapse
import all SetModel.StationaryTower.GenericUltrapower
import all SetModel.StationaryTower.HullOrdinals
import all SetModel.StationaryTower.HullPair
import all SetModel.StationaryTower.ImageOfTrees
import all SetModel.StationaryTower.InternalCollapse
import all SetModel.StationaryTower.MeasureTransfer
import all SetModel.StationaryTower.Normality
import all SetModel.StationaryTower.OmegaClosed
import all SetModel.StationaryTower.Ordinals
import all SetModel.StationaryTower.SmallTowers
import all SetModel.StationaryTower.SymmetricExtension
import all SetModel.StationaryTower.Transfer
import all SetModel.StationaryTower.WellFounded
import all SetModel.StationaryTower.WoodinCapturing
import all SetModel.Suslin.BoundingLemma
import all SetModel.Suslin.Captured
import all SetModel.Suslin.ClassRelations
import all SetModel.Suslin.CodeClasses
import all SetModel.Suslin.CodeParts
import all SetModel.Suslin.CodedRelations
import all SetModel.Suslin.CodesOfTypes
import all SetModel.Suslin.ConeGame
import all SetModel.Suslin.CriticalCodes
import all SetModel.Suslin.EvaluatedCodes
import all SetModel.Suslin.GoodClasses
import all SetModel.Suslin.GoodTree
import all SetModel.Suslin.GoodTreeDefs
import all SetModel.Suslin.InfinitaryCodes
import all SetModel.Suslin.LargerModel
import all SetModel.Suslin.LargestSuslin
import all SetModel.Suslin.LocalConditions
import all SetModel.Suslin.NoDivergence
import all SetModel.Suslin.NotCoSuslin
import all SetModel.Suslin.OrdinalDeterminacy
import all SetModel.Suslin.PointedFunctions
import all SetModel.Suslin.PointedTrees
import all SetModel.Suslin.SecondPeriodicity
import all SetModel.Suslin.SmallTrees
import all SetModel.Suslin.StrongCodes
import all SetModel.Suslin.SuslinCoreDefs
import all SetModel.Suslin.SuslinDescent
import all SetModel.Suslin.SuslinOfCodes
import all SetModel.Suslin.SuslinStructure
import all SetModel.Suslin.SuslinTopDefs
import all SetModel.Suslin.SuslinTrees
import all SetModel.Suslin.SuslinTypes
import all SetModel.Suslin.TraceList
import all SetModel.Suslin.TraceRelations
import all SetModel.Suslin.TreeScale
import all SetModel.Suslin.TreeSections
import all SetModel.Suslin.TreeTypes
import all SetModel.Suslin.TypeClassBound
import all SetModel.Suslin.TypeCodeLength
import all SetModel.Suslin.TypeSemiscale
import all SetModel.Suslin.WellorderedUnions
import all SetModel.Ultrapower.Los
import all SetModel.UniversallyBaire.Absoluteness
import all SetModel.UniversallyBaire.Agreement
import all SetModel.UniversallyBaire.BelowLimit
import all SetModel.UniversallyBaire.BranchMeasures
import all SetModel.UniversallyBaire.ClosedForcing
import all SetModel.UniversallyBaire.Closure
import all SetModel.UniversallyBaire.CollapseReduction
import all SetModel.UniversallyBaire.CountableSystem
import all SetModel.UniversallyBaire.Defs
import all SetModel.UniversallyBaire.ExistsTrees
import all SetModel.UniversallyBaire.Flip
import all SetModel.UniversallyBaire.FlipOfChoice
import all SetModel.UniversallyBaire.GenericPoints
import all SetModel.UniversallyBaire.HomogeneousRanks
import all SetModel.UniversallyBaire.HomogeneousTrees
import all SetModel.UniversallyBaire.InitialTrees
import all SetModel.UniversallyBaire.MartinSolovay
import all SetModel.UniversallyBaire.MeasureSystem
import all SetModel.UniversallyBaire.MissedNames
import all SetModel.UniversallyBaire.MissedSets
import all SetModel.UniversallyBaire.OfTrees
import all SetModel.UniversallyBaire.Pi2
import all SetModel.UniversallyBaire.Preservation
import all SetModel.UniversallyBaire.RealQuantifiers
import all SetModel.UniversallyBaire.Semiscales
import all SetModel.UniversallyBaire.SmallExtensionMeasures
import all SetModel.UniversallyBaire.SuslinSets
import all SetModel.UniversallyBaire.SystemTrees
import all SetModel.UniversallyBaire.Threads
import all SetModel.UniversallyBaire.TreeAbsoluteness
import all SetModel.UniversallyBaire.Trees
import all UltimateL.External.Larson.Agreement
import all UltimateL.External.Steel.GenericEmbedding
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
import all UltimateL.Solution
import all UltimateL.WoodinNotes
import all Woodin2019.Basic.Cardinals
import all Woodin2019.Basic.ClassCollapse
import all Woodin2019.Basic.ElementaryHulls
import all Woodin2019.Basic.Hereditary
import all Woodin2019.Basic.HereditaryOrdinalDefinability
import all Woodin2019.Basic.InnerModels
import all Woodin2019.Basic.InternalHulls
import all Woodin2019.Basic.LevyHereditary
import all Woodin2019.Basic.OrdinalPairing
import all Woodin2019.Basic.SharpsCondensation
import all Woodin2019.Basic.SharpsLos
import all Woodin2019.Basic.SharpsSeeds
import all Woodin2019.Basic.SharpsUltrapower
import all Woodin2019.Basic.StrongLimits
import all Woodin2019.Basic.WeakExtenderModels
import all Woodin2019.Defs
import all Woodin2019.DefsUltimateL
import all Woodin2019.OpenClaims
import all Woodin2019.Section1.AdmissibleOrdinals
import all Woodin2019.Section1.AdmissibleReals
import all Woodin2019.Section1.Constructible
import all Woodin2019.Section1.ConstructibleCondensation
import all Woodin2019.Section1.ConstructibleHOD
import all Woodin2019.Section1.ConstructibleMeasurable
import all Woodin2019.Section1.ConstructibleOrder
import all Woodin2019.Section1.ConstructibleReals
import all Woodin2019.Section1.Determinacy
import all Woodin2019.Section1.DeterminacyDegrees
import all Woodin2019.Section1.DeterminacyGames
import all Woodin2019.Section1.DeterminacyPlus
import all Woodin2019.Section1.DeterminacyTuring
import all Woodin2019.Section1.Extenders
import all Woodin2019.Section1.ExtendersBasic
import all Woodin2019.Section1.ExtendersExtendible
import all Woodin2019.Section1.ExtendersHull
import all Woodin2019.Section1.ExtendersLimit
import all Woodin2019.Section1.ExtendersLos
import all Woodin2019.Section1.ExtendersOfSets
import all Woodin2019.Section1.ExtendersStrong
import all Woodin2019.Section1.ExtendersUltrapower
import all Woodin2019.Section1.ExtendersWellFounded
import all Woodin2019.Section1.InftyBorel
import all Woodin2019.Section1.InftyBorelAbsorption
import all Woodin2019.Section1.InftyBorelCircuits
import all Woodin2019.Section1.InftyBorelClasses
import all Woodin2019.Section1.InftyBorelCollapse
import all Woodin2019.Section1.InftyBorelDefinable
import all Woodin2019.Section1.InftyBorelExtensions
import all Woodin2019.Section1.InftyBorelFactors
import all Woodin2019.Section1.InftyBorelFamilies
import all Woodin2019.Section1.InftyBorelFine
import all Woodin2019.Section1.InftyBorelGeneric
import all Woodin2019.Section1.InftyBorelGenericClaims
import all Woodin2019.Section1.InftyBorelGenericClass
import all Woodin2019.Section1.InftyBorelGenericFunction
import all Woodin2019.Section1.InftyBorelGenericNames
import all Woodin2019.Section1.InftyBorelGenericTails
import all Woodin2019.Section1.InftyBorelGround
import all Woodin2019.Section1.InftyBorelHODUltraproduct
import all Woodin2019.Section1.InftyBorelHODUltraproductAlgebra
import all Woodin2019.Section1.InftyBorelHODUltraproductGeneric
import all Woodin2019.Section1.InftyBorelHODZ
import all Woodin2019.Section1.InftyBorelMeasurable
import all Woodin2019.Section1.InftyBorelMeasure
import all Woodin2019.Section1.InftyBorelNames
import all Woodin2019.Section1.InftyBorelPairForcing
import all Woodin2019.Section1.InftyBorelPairs
import all Woodin2019.Section1.InftyBorelPermutations
import all Woodin2019.Section1.InftyBorelProductForcing
import all Woodin2019.Section1.InftyBorelProducts
import all Woodin2019.Section1.InftyBorelProjectionForcing
import all Woodin2019.Section1.InftyBorelRealExtensions
import all Woodin2019.Section1.InftyBorelReflection
import all Woodin2019.Section1.InftyBorelRows
import all Woodin2019.Section1.InftyBorelSubmodel
import all Woodin2019.Section1.InftyBorelSubmodelCodes
import all Woodin2019.Section1.InftyBorelSymmetric
import all Woodin2019.Section1.InftyBorelSymmetricNames
import all Woodin2019.Section1.InftyBorelSymmetricValues
import all Woodin2019.Section1.InftyBorelTails
import all Woodin2019.Section1.InftyBorelTerms
import all Woodin2019.Section1.InftyBorelTraceAlgebra
import all Woodin2019.Section1.InftyBorelTraceGeneric
import all Woodin2019.Section1.InftyBorelTraces
import all Woodin2019.Section1.InftyBorelTransfer
import all Woodin2019.Section1.InftyBorelUltrafilter
import all Woodin2019.Section1.InftyBorelUltraproducts
import all Woodin2019.Section1.InftyBorelWitness
import all Woodin2019.Section1.InnerModels
import all Woodin2019.Section1.InnerModelsCohen
import all Woodin2019.Section1.InnerModelsCounterexample
import all Woodin2019.Section1.InnerModelsEmbeddings
import all Woodin2019.Section1.InnerModelsHereditary
import all Woodin2019.Section1.InnerModelsIsomorphism
import all Woodin2019.Section1.InnerModelsSymmetric
import all Woodin2019.Section1.InnerModelsTheories
import all Woodin2019.Section1.LargeCardinals
import all Woodin2019.Section1.LargeCardinalsExtendible
import all Woodin2019.Section1.LargeCardinalsMeasurable
import all Woodin2019.Section1.LargeCardinalsSupercompact
import all Woodin2019.Section1.LargeCardinalsUltrapower
import all Woodin2019.Section1.Stationary
import all Woodin2019.Section1.StationarySolovay
import all Woodin2019.Section1.StationarySplitting
import all Woodin2019.Section1.Vopenka
import all Woodin2019.Section1.VopenkaSymmetric
import all Woodin2019.Section2.CodedReals
import all Woodin2019.Section2.CollapseExtension
import all Woodin2019.Section2.ConstructibleHull
import all Woodin2019.Section2.ConstructibleUB
import all Woodin2019.Section2.Continuum
import all Woodin2019.Section2.CountableTransfer
import all Woodin2019.Section2.ForcedMembership
import all Woodin2019.Section2.HullFixed
import all Woodin2019.Section2.HullFixedPair
import all Woodin2019.Section2.HullGeneric
import all Woodin2019.Section2.LargerModel
import all Woodin2019.Section2.LeastData
import all Woodin2019.Section2.LeastDataFormula
import all Woodin2019.Section2.UltimateL
import all Woodin2019.Section2.UniversallyBaire
import all Woodin2019.Section3.HODHypothesis
import all Woodin2019.Section3.StronglyMeasurable
import all Woodin2019.Section4.DeterminacyRealsCategory
import all Woodin2019.Section4.DeterminacyRealsColumns
import all Woodin2019.Section4.DeterminacyRealsForcing
import all Woodin2019.Section4.DeterminacyRealsGame
import all Woodin2019.Section4.DeterminacyRealsHull
import all Woodin2019.Section4.DeterminacyRealsPairs
import all Woodin2019.Section4.DeterminacyRealsQuantifier
import all Woodin2019.Section4.DeterminacyRealsReading
import all Woodin2019.Section4.DeterminacyRealsRegular
import all Woodin2019.Section4.DeterminacyRealsStrategy
import all Woodin2019.Section4.DeterminacyRealsTheorem
import all Woodin2019.Section4.Grounds
import all Woodin2019.Section4.Interpretation
import all Woodin2019.Section4.InterpretationCodes
import all Woodin2019.Section4.InterpretationEmbedding
import all Woodin2019.Section4.InterpretationFormulas
import all Woodin2019.Section4.InterpretationGeneric
import all Woodin2019.Section4.InterpretationMaps
import all Woodin2019.Section4.InterpretationReal
import all Woodin2019.Section4.InterpretationTrees
import all Woodin2019.Section4.NotSealed
import all Woodin2019.Section4.NotSealedProof
import all Woodin2019.Section4.NotSealedStatement
import all Woodin2019.Section4.OrdinalDefinableReals
import all Woodin2019.Section4.ProjectiveCodes
import all Woodin2019.Section4.ProjectiveDefs
import all Woodin2019.Section4.ProjectiveExtensions
import all Woodin2019.Section4.ProjectiveForcing
import all Woodin2019.Section4.ProjectiveGood
import all Woodin2019.Section4.ProjectiveInduction
import all Woodin2019.Section4.ProjectiveMartinSolovay
import all Woodin2019.Section4.ProjectiveMartinSolovayBranch
import all Woodin2019.Section4.ProjectiveMeasureTrees
import all Woodin2019.Section4.ProjectiveQuantifier
import all Woodin2019.Section4.ProjectiveSetModels
import all Woodin2019.Section4.ProjectiveSmallMeasures
import all Woodin2019.Section4.ProjectiveStrongForcing
import all Woodin2019.Section4.ProjectiveStrongWoodin
import all Woodin2019.Section4.ProjectiveTower
import all Woodin2019.Section4.ProjectiveTreeOperations
import all Woodin2019.Section4.ProjectiveTrees
import all Woodin2019.Section4.ProjectiveWellorder
import all Woodin2019.Section4.ProjectiveWoodin
import all Woodin2019.Section4.ReflectedSentence
import all Woodin2019.Section4.Sealing
import all Woodin2019.Section4.SealingBelow
import all Woodin2019.Section4.SealingBounded
import all Woodin2019.Section4.SealingCodes
import all Woodin2019.Section4.SealingCollapse
import all Woodin2019.Section4.SealingEmbedding
import all Woodin2019.Section4.SealingEmbeddingTheorem
import all Woodin2019.Section4.SealingExtensions
import all Woodin2019.Section4.SealingFixed
import all Woodin2019.Section4.SealingFromTowers
import all Woodin2019.Section4.SealingHull
import all Woodin2019.Section4.SealingMeasures
import all Woodin2019.Section4.SealingReflection
import all Woodin2019.Section4.SealingSmall
import all Woodin2019.Section4.SealingTheorem
import all Woodin2019.Section4.SealingTransfer
import all Woodin2019.Section4.SealingTruth
import all Woodin2019.Section4.SealingTruthForms
import all Woodin2019.Section4.SealingTruthSmall
import all Woodin2019.Section4.SealingTruthTheorem
import all Woodin2019.Section4.SealingUltrapower
import all Woodin2019.Section4.SealingUniform
import all Woodin2019.Section4.StrongCardinals
import all Woodin2019.Section4.StrongSealing
import all Woodin2019.Section4.StrongSealingCardinals
import all Woodin2019.Section4.StrongSealingIteration
import all Woodin2019.Section4.StrongSealingModels
import all Woodin2019.Section4.StrongSealingStage
import all Woodin2019.Section4.StrongSealingTower
import all Woodin2019.Section4.TowerSealing
import all Woodin2019.Section4.Towers
import all Woodin2019.Section4.TowersChain
import all Woodin2019.Section4.TowersClosed
import all Woodin2019.Section4.TowersCoherent
import all Woodin2019.Section4.TowersCountable
import all Woodin2019.Section4.TowersCritical
import all Woodin2019.Section4.TowersEmbedding
import all Woodin2019.Section4.TowersExtender
import all Woodin2019.Section4.TowersGood
import all Woodin2019.Section4.TowersGround
import all Woodin2019.Section4.TowersLength
import all Woodin2019.Section4.TowersNormal
import all Woodin2019.Section4.TowersReflect
import all Woodin2019.Section4.TowersSealing
import all Woodin2019.Section4.TowersStrong
import all Woodin2019.Section4.TowersWoodin
import all Woodin2019.Section4.UncodedReal
import all Woodin2019.Section4.WeakSealing
import all Woodin2019.Section4.WeakSealingCollapse
import all Woodin2019.Section4.WeakSealingExtensions
import all Woodin2019.Section4.WeakSealingFormulas
import all Woodin2019.Section4.WoodinGeneric
import all Woodin2019.Section5.UltimateLConjecture
import all Woodin2019.Section5.WeakExtenderHOD
import all Woodin2019.Section6.AxiomI0
import all Woodin2019.Section6.AxiomI0Blueprint
import all Woodin2019.Section6.AxiomI0BlueprintModel
import all Woodin2019.Section6.AxiomI0ClassMaps
import all Woodin2019.Section6.AxiomI0Closed
import all Woodin2019.Section6.AxiomI0Countable
import all Woodin2019.Section6.AxiomI0Hull
import all Woodin2019.Section6.AxiomI0Iterate
import all Woodin2019.Section6.AxiomI0Levels
import all Woodin2019.Section6.AxiomI0Map
import all Woodin2019.Section6.AxiomI0Measure
import all Woodin2019.Section6.AxiomI0Rank
import all Woodin2019.Section6.AxiomI0Remarkable
import all Woodin2019.Section6.AxiomI0Sharp
import all Woodin2019.Section6.AxiomI0Sharps
import all Woodin2019.Section6.AxiomI0Silver
import all Woodin2019.Section6.AxiomI0Theories
import all Woodin2019.Section6.AxiomI0Transfer
import all Woodin2019.Section6.AxiomI0Types
import all Woodin2019.Section6.Bukovsky
import all Woodin2019.Section6.BukovskyAdjoin
import all Woodin2019.Section6.BukovskyFactor
import all Woodin2019.Section6.BukovskyLogic
import all Woodin2019.Section6.BukovskyModelsConsistent
import all Woodin2019.Section6.BukovskyModelsLanguage
import all Woodin2019.Section6.BukovskyModelsSat
import all Woodin2019.Section6.BukovskyModelsTree
import all Woodin2019.Section6.BukovskyNewSubset
import all Woodin2019.Section6.ChainCondition
import all Woodin2019.Section6.ChainConditionBasic
import all Woodin2019.Section6.ChainConditionCover
import all Woodin2019.Section6.ChainConditionSplit
import all Woodin2019.Section6.ClassMaps
import all Woodin2019.Section6.ClassTransfer
import all Woodin2019.Section6.Correctness
import all Woodin2019.Section6.CorrectnessBaire
import all Woodin2019.Section6.CorrectnessChoice
import all Woodin2019.Section6.CorrectnessCodes
import all Woodin2019.Section6.CorrectnessCollapse
import all Woodin2019.Section6.CorrectnessCollapseModel
import all Woodin2019.Section6.CorrectnessCond
import all Woodin2019.Section6.CorrectnessCover
import all Woodin2019.Section6.CorrectnessDerived
import all Woodin2019.Section6.CorrectnessEquality
import all Woodin2019.Section6.CorrectnessExtension
import all Woodin2019.Section6.CorrectnessFactor
import all Woodin2019.Section6.CorrectnessGeneric
import all Woodin2019.Section6.CorrectnessGenericity
import all Woodin2019.Section6.CorrectnessGround
import all Woodin2019.Section6.CorrectnessHomogeneity
import all Woodin2019.Section6.CorrectnessInclusion
import all Woodin2019.Section6.CorrectnessInner
import all Woodin2019.Section6.CorrectnessLevy
import all Woodin2019.Section6.CorrectnessModel
import all Woodin2019.Section6.CorrectnessNames
import all Woodin2019.Section6.CorrectnessProduct
import all Woodin2019.Section6.CorrectnessReflection
import all Woodin2019.Section6.CorrectnessRelations
import all Woodin2019.Section6.CorrectnessSuslin
import all Woodin2019.Section6.CorrectnessSymmetric
import all Woodin2019.Section6.CorrectnessSystems
import all Woodin2019.Section6.CorrectnessTransfer
import all Woodin2019.Section6.CorrectnessTrees
import all Woodin2019.Section6.CorrectnessTruth
import all Woodin2019.Section6.CorrectnessWoodin
import all Woodin2019.Section6.CountableClasses
import all Woodin2019.Section6.Cover
import all Woodin2019.Section6.CoverChains
import all Woodin2019.Section6.CoverClasses
import all Woodin2019.Section6.Definability
import all Woodin2019.Section6.DefinabilityFormula
import all Woodin2019.Section6.DownwardAbsoluteness
import all Woodin2019.Section6.ElementaryChains
import all Woodin2019.Section6.ElementaryCovers
import all Woodin2019.Section6.ExtenderAbsoluteness
import all Woodin2019.Section6.ExtenderClosed
import all Woodin2019.Section6.ExtenderModels
import all Woodin2019.Section6.ExtenderModelsGeneric
import all Woodin2019.Section6.ExtenderModelsReflect
import all Woodin2019.Section6.ExtenderModelsSets
import all Woodin2019.Section6.ExtenderModelsSmall
import all Woodin2019.Section6.ExtenderSpace
import all Woodin2019.Section6.ExtenderTowers
import all Woodin2019.Section6.Genericity
import all Woodin2019.Section6.GenericityArithmetic
import all Woodin2019.Section6.GenericityMeasure
import all Woodin2019.Section6.GoldbergNames
import all Woodin2019.Section6.HODCofinality
import all Woodin2019.Section6.HODExtendible
import all Woodin2019.Section6.HODReflection
import all Woodin2019.Section6.HODReflectionEmbedding
import all Woodin2019.Section6.HODReflectionFormulas
import all Woodin2019.Section6.HODWeakExtender
import all Woodin2019.Section6.HamkinsEmbeddings
import all Woodin2019.Section6.HamkinsTheorem
import all Woodin2019.Section6.ImageModel
import all Woodin2019.Section6.IteratedUltrapower
import all Woodin2019.Section6.IteratedUltrapowerClass
import all Woodin2019.Section6.IteratedUltrapowerExtender
import all Woodin2019.Section6.IteratedUltrapowerMeasure
import all Woodin2019.Section6.NormalFine
import all Woodin2019.Section6.OmegaLogic
import all Woodin2019.Section6.PairComponents
import all Woodin2019.Section6.PrikryClosure
import all Woodin2019.Section6.PrikryGeneric
import all Woodin2019.Section6.ProductAbsolute
import all Woodin2019.Section6.ProductCardinals
import all Woodin2019.Section6.ProductDistributive
import all Woodin2019.Section6.ProductForcing
import all Woodin2019.Section6.ProductSequence
import all Woodin2019.Section6.ProductUltrapower
import all Woodin2019.Section6.SupercompactAbsoluteness
import all Woodin2019.Section6.SymmetricOverInner
import all Woodin2019.Section6.UltimateLConjecture
import all Woodin2019.Section6.Uniqueness
import all Woodin2019.Section6.UniquenessSmall
import all Woodin2019.Section6.Universality
import all Woodin2019.Section6.VopenkaCardinals
import all Woodin2019.Section6.WeakExtenderCover
import all Woodin2019.Section6.WeakExtenderMeasurable
import all Woodin2019.Section6.WeakExtenderReflection

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks, or that `packageLabels` gives. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

There is one `import all` line per module of the library and per module of the packages that it uses: a module that is missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. `scripts/audit_imports.py` writes the lines.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or in the packages
`SetModel` and `Woodin2019`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("Feng, Magidor and Woodin, characterization by trees", ``SetModel.isUB_iff_isCompl),
   ("Steel, Corollary 5.6(2)", ``UltimateL.Steel.corollary5_6_2),
   ("Larson, agreement of V[J] and V[H]", ``UltimateL.Larson.agreement),
   ("Woodin, Weak Sealing Theorem", ``Woodin2019.theorem4_9_2),
   ("Woodin, Remark 4.4", ``Woodin2019.Seal.notSealed)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("Theorem 2.1", ``UltimateL.theorem2_1),
   ("Lemma 2.6 (projection)", ``UltimateL.Frame.projection),
   ("Lemma 2.7 (closure)", ``UltimateL.dirClosed_xR),
   ("Lemma 2.8 (capturing)", ``UltimateL.Frame.capturing),
   ("Corollary 2.9 (self-generic model)", ``UltimateL.Frame.selfGeneric),
   ("Lemma 2.12 (covering)", ``UltimateL.Frame.covering),
   ("Corollary 2.13 (unbounded)", ``UltimateL.Frame.unbounded),
   ("Lemma 2.14 (order type)", ``UltimateL.Frame.exists_otp),
   ("Lemma 2.14 (collapse of δ)", ``UltimateL.Frame.e_δ),
   ("Lemma 2.14 (collapse of 𝒳_*)", ``UltimateL.Frame.col_mₗ),
   ("Lemma 2.14", ``UltimateL.Frame.computation_collapse),
   ("Lemma 2.15 (generic filter)", ``UltimateL.Frame.G),
   ("Lemma 2.17 (E_x is dense)", ``UltimateL.Frame.dense_E),
   ("Lemma 2.17 (well-foundedness)", ``UltimateL.Frame.exists_isColl),
   ("Lemma 2.17 (values)", ``UltimateL.Frame.isColl_value),
   ("Lemma 2.17", ``UltimateL.Frame.key_ultrapower),
   ("Equality (Υ), first inclusion", ``UltimateL.Frame.exists_ε_eq_ηΘ),
   ("Equality (Υ), second inclusion", ``UltimateL.Frame.exists_ηΘ_eq_ε),
   ("Equality (Υ)", ``UltimateL.Frame.equality),
   ("Theorem 3.2", ``SetModel.isUB_iff_isCompl),
   ("Lemma 3.3", ``SetModel.IsUB.chkEmb),
   ("Theorem 3.4, inclusion", ``UltimateL.image_uBs_subset),
   ("Theorem 3.4, full tower", ``UltimateL.towerSealing_full),
   ("Theorem 3.4", ``UltimateL.theorem3_4),
   ("Theorem 3.7", ``UltimateL.theorem3_7),
   ("Corollary 3.8", ``UltimateL.corollary3_8),
   ("Corollary 3.9, main step", ``UltimateL.not_isUltimateL_of_weakExtender),
   ("Corollary 3.9", ``UltimateL.corollary3_9),
   ("Steel, Corollary 5.6(2)", ``UltimateL.Steel.corollary5_6_2),
   ("Larson, agreement of V[J] and V[H]", ``UltimateL.Larson.agreement),
   ("Woodin, Weak Sealing Theorem", ``Woodin2019.theorem4_9_2),
   ("Woodin, Remark 4.4", ``Woodin2019.Seal.notSealed)]

/-- The labels of the numbered results that the packages prove. Their docstrings do not use the labels of
this paper. -/
meta def packageLabels : List (Name × String) :=
  [(``SetModel.isUB_iff_isCompl, "thm:FMW"), (``SetModel.IsUB.chkEmb, "lemma:preservation"),
   (``Woodin2019.theorem4_9_2, "woodin:weak-sealing"), (``Woodin2019.Seal.notSealed, "woodin:wellorder")]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/UltimateL/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``UltimateLChallenge.exists_genExt, ``UltimateLChallenge.genExt_unique, ``UltimateLChallenge.theorem2_1,
    ``UltimateLChallenge.towerSealing_full, ``UltimateLChallenge.theorem3_4, ``UltimateLChallenge.theorem3_7,
    ``UltimateLChallenge.corollary3_8, ``UltimateLChallenge.not_isUltimateL_of_weakExtender,
    ``UltimateLChallenge.corollary3_9]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `SetModel`, the package of set theory,
or under the root `UltimateL` (`External/`, the paper's library and the Solution), but not the
Challenge. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`SetModel).isPrefixOf m || (`UltimateL).isPrefixOf m && m != `UltimateL.Challenge

/-- Whether `m` is a module of the libraries or of another package that the library uses. The search for the results
that a proof uses follows the constants of these modules. -/
meta def isSearchedModule (m : Name) : Bool :=
  isLibraryModule m || [`DerivedModel, `Larson2012, `Woodin2019].any (·.isPrefixOf m)

/-- The constants declared in the modules that satisfy `p`. -/
meta def constantsOf (env : Environment) (p : Name → Bool) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if p m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no comma, and no space unless they begin like a label of a lemma or a
corollary: the candidates for its TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    let spaces : Bool := part.toList.any (·.isWhitespace) && !("lemma:".isPrefixOf part || "cor:".isPrefixOf part)
    if inside && !part.isEmpty && !part.toList.contains ',' && !spaces then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := constantsOf env isLibraryModule
  let searched := constantsOf env isSearchedModule
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env searched deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← match packageLabels.lookup n with
      | some l => pure #[l]
      | none => docLabels env n
    let uses := resultUses env searched results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
